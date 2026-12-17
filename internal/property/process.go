package property

import (
	"bufio"
	"bytes"
	"context"
	"embed"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"syscall"
	"time"
)

//go:embed worker/*.go
var runtimeFiles embed.FS

// Build compiles the original files together with a temporary test via a
// go command overlay. No generated source is installed in the user's tree.
func (a *Adapter) Build(tmp, dir, pkg, name string, files []string) (*exec.Cmd, error) {
	root, err := filepath.Abs(dir)
	if err != nil {
		return nil, err
	}
	overlay := map[string]string{}
	add := func(filename string, src *ast.File, fs *token.FileSet) error {
		src.Name = id(pkg)
		var buf bytes.Buffer
		if err := format.Node(&buf, fs, src); err != nil {
			return err
		}
		dest := filepath.Join(tmp, filename)
		if err := os.WriteFile(dest, buf.Bytes(), 0600); err != nil {
			return err
		}
		virtual := filepath.Join(root, filename)
		if _, err := os.Stat(virtual); !os.IsNotExist(err) {
			return fmt.Errorf("test file collision at %s", virtual)
		}
		overlay[virtual] = dest
		files = append(files, filename)
		return nil
	}
	entries, err := runtimeFiles.ReadDir("worker")
	if err != nil {
		return nil, err
	}
	for _, f := range entries {
		if strings.HasSuffix(f.Name(), "_test.go") {
			continue
		}
		data, err := runtimeFiles.ReadFile("worker/" + f.Name())
		if err != nil {
			return nil, err
		}
		fs := token.NewFileSet()
		src, err := parser.ParseFile(fs, f.Name(), data, 0)
		if err != nil {
			return nil, err
		}
		if err = add("goverify_"+f.Name(), src, fs); err != nil {
			return nil, err
		}
	}
	fs := token.NewFileSet()
	test, err := parser.ParseFile(fs, "goverify_test.go", "package worker\nimport \"testing\"", 0)
	if err != nil {
		return nil, err
	}
	test.Decls = append(test.Decls, a.Test(name))
	if err = add("goverify_test.go", test, fs); err != nil {
		return nil, err
	}
	data, err := json.Marshal(struct{ Replace map[string]string }{overlay})
	if err != nil {
		return nil, err
	}
	config := filepath.Join(tmp, "overlay.json")
	if err = os.WriteFile(config, data, 0600); err != nil {
		return nil, err
	}
	bin := filepath.Join(tmp, "test.exe")
	args := []string{"test", "-c", "-vet=off", "-overlay", config, "-o", bin}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	build := exec.CommandContext(ctx, "go", append(args, files...)...)
	build.Dir = root
	target := "linux"
	if runtime.GOOS == "windows" || runtime.GOOS == "freebsd" {
		target = runtime.GOOS
	}
	build.Env = append(os.Environ(), "GOARCH=386", "GOOS="+target, "CGO_ENABLED=0")
	if out, err := build.CombinedOutput(); err != nil {
		return nil, fmt.Errorf("build 32-bit test: %w\n%s", err, out)
	}
	args = []string{"-test.run=^TestGoVerifyProperties$", "-test.timeout=0"}
	runner := os.Getenv("GO_VERIFY_386_RUNNER")
	if runner == "" {
		runner, _ = exec.LookPath("go_" + target + "_386_exec")
	}
	cmd := exec.Command(bin, args...)
	if runner != "" {
		cmd = exec.Command(runner, append([]string{bin}, args...)...)
	}
	cmd.Dir = root
	return cmd, nil
}

// StartGo prefers native execution. A cross-runner can also be supplied
// explicitly, including on hosts with no Linux binary support.
func StartGo(cmd *exec.Cmd) (*Process, error) {
	p, err := Start(cmd)
	if errors.Is(err, syscall.ENOEXEC) && runtime.GOOS != "windows" && runtime.GOOS != "freebsd" && os.Getenv("GO_VERIFY_386_RUNNER") == "" {
		if emulator, lookupErr := exec.LookPath("qemu-i386"); lookupErr == nil {
			fallback := exec.Command(emulator, cmd.Args...)
			fallback.Dir = cmd.Dir
			return Start(fallback)
		}
	}
	return p, err
}

// A persistent process amortizes compilation across cases and shrinking.
type Process struct {
	cmd  *exec.Cmd
	send *json.Encoder
	in   io.WriteCloser
	out  *bufio.Reader
}

func Start(cmd *exec.Cmd) (*Process, error) {
	in, err := cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	out, err := cmd.StdoutPipe()
	if err != nil {
		in.Close()
		return nil, err
	}
	cmd.Stderr = os.Stderr
	if err = cmd.Start(); err != nil {
		in.Close()
		out.Close()
		return nil, err
	}
	return &Process{cmd, json.NewEncoder(in), in, bufio.NewReader(out)}, nil
}

func (p *Process) Close() {
	p.in.Close()
	p.cmd.Process.Kill()
	p.cmd.Wait()
}

func (p *Process) Exchange(req, response any, timeout time.Duration) error {
	timer := time.AfterFunc(timeout, func() { p.cmd.Process.Kill() })
	err := p.exchange(req, response)
	if !timer.Stop() {
		return context.DeadlineExceeded
	}
	return err
}
func (p *Process) exchange(req, response any) error {
	if err := p.send.Encode(req); err != nil {
		return err
	}
	for {
		line, err := p.out.ReadString('\n')
		if err != nil {
			return fmt.Errorf("worker stopped: %w", err)
		}
		if data, ok := strings.CutPrefix(line, "GV-REPLY "); ok {
			return json.Unmarshal([]byte(data), response)
		}
		if strings.TrimSpace(line) != "" {
			fmt.Fprint(os.Stderr, line)
		}
	}
}

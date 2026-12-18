package property

import (
	"bufio"
	"bytes"
	"context"
	"embed"
	"encoding/json"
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
	"strconv"
	"strings"
	"time"

	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ast/astutil"
)

//go:embed worker/*.go
var runtimeFiles embed.FS

// Build compiles the original files together with a temporary test via a
// go command overlay. No generated source is installed in the user's tree.
func (a *Adapter) Build(tmp, dir, pkg, name string, files []string) (*exec.Cmd, error) {
	if strconv.IntSize != ir.WordBits {
		return nil, fmt.Errorf("concrete tests require a %d-bit host, got %s/%s", ir.WordBits, runtime.GOOS, runtime.GOARCH)
	}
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
	for _, imp := range a.imports {
		astutil.AddNamedImport(fs, test, imp.Name(), imp.Imported().Path())
	}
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
	// Use the verifier's native target even if the shell is configured
	// for cross-compilation.
	build.Env = append(os.Environ(), "GOARCH="+runtime.GOARCH, "GOOS="+runtime.GOOS, "CGO_ENABLED=0")
	if out, err := build.CombinedOutput(); err != nil {
		return nil, fmt.Errorf("build native test: %w\n%s", err, out)
	}
	cmd := exec.Command(bin, "-test.run=^TestGoVerifyProperties$", "-test.timeout=0")
	cmd.Dir = root
	return cmd, nil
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
	reader := p.out
	for {
		line, err := reader.ReadString('\n')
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

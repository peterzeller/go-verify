package main

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"go/token"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"time"

	"github.com/gofrs/flock"
)

// Only inputs to the embedded library belong here. In particular a project
// path, generated program or proof must never be needed to build the core.
type lakeCore struct {
	goos, arch, toolchain string
	config, target        string
	library, memory       string
}

func embeddedCore(native bool) lakeCore {
	c := lakeCore{runtime.GOOS, runtime.GOARCH, toolchain, checkConfig, "+Memory:olean", library, memoryLibrary}
	if native {
		c.config, c.target = nativeCheckConfig, "GoVerifyCore:shared"
	}
	return c
}

func (c lakeCore) key() string {
	h := sha256.New()
	for _, s := range []string{c.goos, c.arch, c.toolchain, c.config, c.target, c.library, c.memory} {
		fmt.Fprintf(h, "%d:", len(s))
		io.WriteString(h, s)
	}
	return fmt.Sprintf("%x", h.Sum(nil))
}

func (c lakeCore) setup(dir string) {
	writeChanged(filepath.Join(dir, "lakefile.toml"), c.config)
	writeChanged(filepath.Join(dir, "lean-toolchain"), c.toolchain)
	writeChanged(filepath.Join(dir, "GoVerify.lean"), c.library)
	writeChanged(filepath.Join(dir, "Memory.lean"), c.memory)
}

// Build in an empty workspace. Never publish artifacts from a checkout,
// even if its own proof and audit succeeded.
func (c lakeCore) compile(dir string) {
	c.setup(dir)
	cmd := exec.Command("lake", "--rehash", "--quiet", "--no-ansi", "build", c.target)
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "LEAN_PATH=", "LEAN_SRC_PATH=", "GOVERIFY_REPLAY_DIR=")
	start := time.Now()
	out, err := cmd.CombinedOutput()
	recordLeanTime("Lake Core", start)
	if err != nil {
		fail(failure, token.Position{}, "lake build core: %v\n%s", err, out)
	}
	for _, name := range []string{"GoVerify", "Memory"} {
		path := filepath.Join(dir, ".lake", "build", "lib", "lean", name+".olean")
		if info, err := os.Stat(path); err != nil || !info.Mode().IsRegular() || info.Size() == 0 {
			fail(failure, token.Position{}, "Lake did not produce %s", path)
		}
	}
}

// Detect incomplete or damaged snapshots, including missing native libraries
// and Lake traces. This runs only when populating a new checkout.
func coreDigest(dir string) ([]byte, error) {
	h := sha256.New()
	err := fs.WalkDir(os.DirFS(dir), ".", func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		info, err := d.Info()
		if err != nil {
			return err
		}
		if !info.Mode().IsRegular() {
			return fmt.Errorf("unexpected core entry %s", path)
		}
		fmt.Fprintf(h, "%d:%s:%d:", len(path), path, info.Size())
		f, err := os.Open(filepath.Join(dir, path))
		if err != nil {
			return err
		}
		defer f.Close()
		_, err = io.Copy(h, f)
		return err
	})
	return h.Sum(nil), err
}

func intactCore(dir string) bool {
	want, err := os.ReadFile(filepath.Join(dir, "digest"))
	if err != nil {
		return false
	}
	got, err := coreDigest(filepath.Join(dir, "build"))
	return err == nil && bytes.Equal(want, got)
}

// The checkout lock is already held. Serialize just the build and initial
// copy for this core key. Lake --rehash writes hash files, so give each
// checkout its own files (no hard links) before running any project code.
func installCore(cache, project string, compile func(string)) {
	build := filepath.Join(project, ".lake", "build")
	if info, err := os.Stat(build); err == nil && info.IsDir() {
		return
	}
	must(privateDir(cache))
	lock := flock.New(filepath.Join(cache, "build.lock"))
	must(lock.Lock())
	defer lock.Unlock()

	snapshot := filepath.Join(cache, "snapshot")
	if !intactCore(snapshot) {
		tmp, err := os.MkdirTemp(cache, "compile-")
		must(err)
		defer os.RemoveAll(tmp)
		compile(tmp)
		lake := filepath.Join(tmp, ".lake")
		digest, err := coreDigest(filepath.Join(lake, "build"))
		must(err)
		must(os.WriteFile(filepath.Join(lake, "digest"), digest, 0600))
		must(os.RemoveAll(snapshot))
		must(os.Rename(lake, snapshot))
	}

	must(os.MkdirAll(filepath.Dir(build), 0700))
	tmp, err := os.MkdirTemp(filepath.Dir(build), "install-")
	must(err)
	defer os.RemoveAll(tmp)
	must(os.CopyFS(tmp, os.DirFS(filepath.Join(snapshot, "build"))))
	must(os.Rename(tmp, build))
}

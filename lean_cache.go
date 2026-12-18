package main

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
)

// Each module depends on the preceding module's source and compiled output.
// The only other imports on the isolated search path come from the toolchain.
type digest [sha256.Size]byte

type leanCache struct {
	root          string
	library       digest
	reused, built int
}

func leanCacheDir() string {
	root := os.Getenv("GOVERIFY_CACHE")
	if root == "off" {
		return ""
	}
	if root == "" {
		base, err := os.UserCacheDir()
		if err != nil {
			return ""
		}
		root = filepath.Join(base, "go-verify")
	}
	if !filepath.IsAbs(root) {
		fmt.Fprintln(os.Stderr, "Ignoring relative GOVERIFY_CACHE. Use an absolute private directory or off.")
		return ""
	}
	return filepath.Join(root, "lean-v1")
}

func (c *leanCache) prepare(dir string) {
	if c.root != "" {
		// Elan must select the same pinned toolchain for discovery and compilation.
		write(filepath.Join(dir, "lean-toolchain"), toolchain)
		key, err := c.open(dir)
		if err == nil {
			c.library = c.build(dir, "GoVerify", library, key, failure)
			return
		}
		fmt.Fprintln(os.Stderr, "Lean cache unavailable, compiling from source:", err)
		c.root = ""
	}
	installLibrary(dir)
}

func (c *leanCache) open(dir string) (digest, error) {
	if err := os.MkdirAll(c.root, 0700); err != nil {
		return digest{}, err
	}
	info, err := os.Lstat(c.root)
	if err != nil {
		return digest{}, err
	}
	if !info.IsDir() || (runtime.GOOS != "windows" && info.Mode().Perm()&0077 != 0) {
		return digest{}, fmt.Errorf("expected a private cache directory at %s", c.root)
	}
	cmd := exec.Command("lean", "--print-prefix")
	cmd.Dir = dir
	out, err := cmd.Output()
	if err != nil {
		return digest{}, err
	}
	prefix := strings.TrimSpace(string(out))
	if !filepath.IsAbs(prefix) {
		return digest{}, fmt.Errorf("invalid Lean installation path %q", prefix)
	}
	return leanToolchainKey(prefix, cmd.Path)
}

// Hash the search path once per command, even when timestamps are preserved.
// This includes transitive standard-library imports without trying to parse
// user import syntax in Go. A nonstandard layout falls back to a clean build.
func leanToolchainKey(prefix, launcher string) (digest, error) {
	h := sha256.New()
	fmt.Fprintf(h, "lean-v1\x00%s\x00%s\x00%s\x00", runtime.GOOS, runtime.GOARCH, toolchain)
	hashFile := func(path string) error {
		f, err := os.Open(path)
		if err != nil {
			return err
		}
		defer f.Close()
		content := sha256.New()
		if _, err := io.Copy(content, f); err != nil {
			return err
		}
		fmt.Fprintf(h, "%s\x00", path)
		h.Write(content.Sum(nil))
		return nil
	}
	bin := "lean"
	if runtime.GOOS == "windows" {
		bin += ".exe"
	}
	for _, path := range []string{launcher, filepath.Join(prefix, "bin", bin)} {
		if err := hashFile(path); err != nil {
			return digest{}, err
		}
	}
	err := filepath.WalkDir(filepath.Join(prefix, "lib", "lean"), func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.Type()&os.ModeSymlink != 0 {
			return fmt.Errorf("symlink in Lean library at %s", path)
		}
		if !d.IsDir() {
			switch filepath.Ext(path) {
			case ".olean", ".so", ".dylib", ".dll":
				return hashFile(path)
			}
		}
		return nil
	})
	return digest(h.Sum(nil)), err
}

func moduleKey(parent digest, name, source string) digest {
	h := sha256.New()
	h.Write(parent[:])
	io.WriteString(h, name+"\x00")
	io.WriteString(h, source)
	return digest(h.Sum(nil))
}

// Bind the output to the full input key. A truncated entry, or a valid entry
// copied under another key, must never count as a successful compilation.
func outputKey(input digest, data []byte) digest {
	h := sha256.New()
	h.Write(input[:])
	h.Write(data)
	return digest(h.Sum(nil))
}

func (c *leanCache) build(dir, name, source string, parent digest, status int, imports ...string) digest {
	write(filepath.Join(dir, name+".lean"), source)
	if c.root == "" {
		compile(dir, name, status, imports...)
		return digest{}
	}
	input := moduleKey(parent, name, source)
	path := filepath.Join(c.root, fmt.Sprintf("%s-%x", name, input))
	object := filepath.Join(dir, name+".olean")
	if data, key := loadModule(path, input); data != nil {
		must(os.WriteFile(object, data, 0600))
		c.reused++
		return key
	}
	c.built++
	compile(dir, name, status, imports...)
	data, err := os.ReadFile(object)
	must(err)
	key := outputKey(input, data)
	if err := storeModule(path, key, data); err != nil {
		fmt.Fprintln(os.Stderr, "Disabling Lean cache after write failure:", err)
		c.root = ""
	}
	return key
}

func loadModule(path string, input digest) ([]byte, digest) {
	info, err := os.Lstat(path)
	if err != nil || !info.Mode().IsRegular() {
		return nil, digest{}
	}
	data, err := os.ReadFile(path)
	if err != nil || len(data) <= sha256.Size {
		return nil, digest{}
	}
	body := data[sha256.Size:]
	key := outputKey(input, body)
	if !bytes.Equal(data[:sha256.Size], key[:]) {
		return nil, digest{}
	}
	return body, key
}

// Publish only successful, complete objects. Concurrent checks may build the
// same entry, but neither can read the other's partially written object.
func storeModule(path string, key digest, data []byte) error {
	f, err := os.CreateTemp(filepath.Dir(path), ".building-*")
	if err != nil {
		return err
	}
	defer os.Remove(f.Name())
	if _, err = f.Write(key[:]); err == nil {
		_, err = f.Write(data)
	}
	closeErr := f.Close()
	if err != nil {
		return err
	}
	if closeErr != nil {
		return closeErr
	}
	return os.Rename(f.Name(), path)
}

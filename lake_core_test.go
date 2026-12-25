package main

import (
	"errors"
	"os"
	"path/filepath"
	"sync"
	"sync/atomic"
	"testing"
)

func TestCoreKey(t *testing.T) {
	c := embeddedCore(false)
	key := c.key()
	if embeddedCore(false).key() != key || embeddedCore(true).key() == key {
		t.Fatal("expected stable, distinct keys for the two tactic modes")
	}
	for name, change := range map[string]func(*lakeCore){
		"os":        func(c *lakeCore) { c.goos += "2" },
		"arch":      func(c *lakeCore) { c.arch += "2" },
		"toolchain": func(c *lakeCore) { c.toolchain += "2" },
		"config":    func(c *lakeCore) { c.config += "2" },
		"target":    func(c *lakeCore) { c.target += "2" },
		"library":   func(c *lakeCore) { c.library += "2" },
		"memory":    func(c *lakeCore) { c.memory += "2" },
	} {
		other := c
		change(&other)
		if other.key() == key {
			t.Errorf("changing %s did not invalidate the core", name)
		}
	}
}

func TestConcurrentCore(t *testing.T) {
	cache := filepath.Join(t.TempDir(), "core")
	var builds atomic.Int32
	compile := func(dir string) {
		builds.Add(1)
		write(filepath.Join(dir, ".lake/build/Memory.olean"), "compiled")
	}
	projects := []string{t.TempDir(), t.TempDir(), t.TempDir()}
	var wg sync.WaitGroup
	start := make(chan struct{})
	for _, dir := range projects {
		wg.Add(1)
		go func() {
			defer wg.Done()
			<-start
			d := diagnose(func() { installCore(cache, dir, compile) })
			if d.status != verified {
				t.Error(d.text)
			}
		}()
	}
	close(start)
	wg.Wait()
	if builds.Load() != 1 {
		t.Fatalf("compiled the same core %d times", builds.Load())
	}
	for _, dir := range projects {
		path := filepath.Join(dir, ".lake/build/Memory.olean")
		if contents(t, path) != "compiled" {
			t.Fatal("checkout received a modified core")
		}
		write(path, "modified")
	}
	if !intactCore(filepath.Join(cache, "snapshot")) {
		t.Fatal("a checkout changed the published core")
	}
}

func TestCoreRecovery(t *testing.T) {
	cache := filepath.Join(t.TempDir(), "core")
	project := t.TempDir()
	d := diagnose(func() {
		installCore(cache, project, func(dir string) {
			write(filepath.Join(dir, ".lake/build/Memory.olean"), "partial")
			must(errors.New("build interrupted"))
		})
	})
	if d.status != failure {
		t.Fatal("accepted a failed build")
	}
	for _, path := range []string{filepath.Join(cache, "snapshot"), filepath.Join(project, ".lake/build")} {
		if _, err := os.Stat(path); !os.IsNotExist(err) {
			t.Fatalf("published an incomplete build at %s", path)
		}
	}

	builds := 0
	compile := func(dir string) {
		builds++
		write(filepath.Join(dir, ".lake/build/Memory.olean"), "complete")
	}
	installCore(cache, project, compile)
	object := filepath.Join(cache, "snapshot/build/Memory.olean")
	write(object, "damaged!")
	installCore(cache, t.TempDir(), compile)
	if err := os.Remove(object); err != nil {
		t.Fatal(err)
	}
	installCore(cache, t.TempDir(), compile)
	if builds != 3 || contents(t, object) != "complete" {
		t.Fatal("did not rebuild a damaged or incomplete snapshot")
	}
}

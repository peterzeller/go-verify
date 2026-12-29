package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// savedProof names the file with the proof for a program of a test. The
// search is slow, so the tests check what it once found. The text is the
// answer to a failing test, not a part of it.
//
// GOVERIFY_PROVE=5m searches for each missing proof that long, and saves what
// it finds, holes included.
func savedProof(t *testing.T) string {
	clean := func(r rune) rune {
		if strings.ContainsRune(`<>:"\|?*,'`, r) {
			return '_'
		}
		return r
	}
	return filepath.Join("testdata", "proofs", strings.Map(clean, t.Name())+".antt")
}

func anttChecker(t *testing.T, src *source) *checker {
	t.Helper()
	c := &checker{src: src, visiting: map[string]bool{}, checked: map[string][]string{}, quiet: true}
	t.Cleanup(c.closeAntt)
	return c
}

// proveSaved checks the program of a test against its saved proof, which it
// returns.
func proveSaved(t *testing.T, src *source, name string) string {
	t.Helper()
	path := savedProof(t)
	if _, err := os.Stat(path); err != nil {
		text := os.Getenv("GOVERIFY_PROVE")
		if text == "" {
			t.Fatalf("%s is missing. GOVERIFY_PROVE=5m searches for it.", path)
		}
		limit, err := time.ParseDuration(text)
		if err != nil {
			t.Fatal(err)
		}
		c := anttChecker(t, src)
		c.searchTime = limit
		if d := diagnose(func() { write(path, c.searchAntt(src.translate(name)).proof) }); d.status != verified {
			t.Fatalf("%s: %s", statusName(d.status), d.text)
		}
		c.closeAntt()
		c.projects = nil
	}
	proof := contents(t, path)
	if d := checkText(t, src, name, proof); d.status != verified {
		t.Fatalf("%s: %s: %s", path, statusName(d.status), d.text)
	}
	return proof
}

// checkText checks a program against the text of a proof.
func checkText(t *testing.T, src *source, name, proof string) diagnostic {
	t.Helper()
	c := anttChecker(t, src)
	defer c.closeAntt()
	return diagnose(func() {
		c.verifyInput(&proofInput{a: src.translate(name), path: savedProof(t), proof: proof})
	})
}

// proveClaim checks the function F of a program against its saved proof. An
// edit makes the contract false, or the program unsafe, so that the proof no
// longer fits.
func proveClaim(t *testing.T, body, spec, before, after string) {
	t.Helper()
	proof := proveSaved(t, load(pointerFixture(t, body, spec), ""), "F")
	switch {
	case strings.Count(spec, before) == 1:
		spec = strings.Replace(spec, before, after, 1)
	case strings.Count(body, before) == 1:
		body = strings.Replace(body, before, after, 1)
	default:
		t.Fatalf("expected %q once", before)
	}
	refuse(t, load(pointerFixture(t, body, spec), ""), "F", proof)
}

// refuse checks that a proof of a program doesn't fit a false neighbor. The
// neighbor must still be a program that antt could check.
func refuse(t *testing.T, src *source, name, proof string) {
	t.Helper()
	d := checkText(t, src, name, proof)
	if d.status != unproved || !strings.Contains(d.text, "antt Proof or Audit") {
		t.Fatalf("expected a refused proof, got %s: %s", statusName(d.status), d.text)
	}
}

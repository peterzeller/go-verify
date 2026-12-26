package main

import (
	"strings"
	"testing"
)

// go_mem_vcs and go_mem_close, the built-in automation for every proof, take
// directed steps and must never reach an open-ended proof search. The one
// exception closes conditions about owned values, which need case splits over
// their parts. Its search has fixed limits.
func TestAutomationHasNoSearch(t *testing.T) {
	start := strings.Index(memoryLibrary, "/-! ## Proof automation -/")
	if start < 0 || !strings.Contains(memoryLibrary[start:], `elab "go_mem_vcs "`) ||
		!strings.Contains(memoryLibrary[start:], `elab "go_mem_close"`) {
		t.Fatal("missing go_mem_vcs or go_mem_close")
	}
	automation := memoryLibrary[start:]
	before, rest, found := strings.Cut(automation, `elab "go_mem_owned_close"`)
	search, after, ended := strings.Cut(rest, "\n\n")
	if !found || !ended || strings.Count(search, "| grind (splits := 25) (ematch := 12) [") != 1 || strings.Count(search, "| grind") != 1 {
		t.Fatal("go_mem_owned_close needs exactly one search with limits")
	}
	automation = before + after
	for _, tactic := range []string{"grind", "aesop", "exact?", "apply?", "native_decide", "simp_all"} {
		if strings.Contains(automation, tactic) {
			t.Errorf("the automation can reach %s", tactic)
		}
	}
}

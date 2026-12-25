package main

import (
	"strings"
	"testing"
)

// go_mem_vcs and go_mem_close, the built-in automation for every proof, take
// only directed steps: they must never reach an open-ended proof search.
func TestAutomationHasNoSearch(t *testing.T) {
	start := strings.Index(memoryLibrary, "/-! ## Proof automation -/")
	if start < 0 || !strings.Contains(memoryLibrary[start:], `elab "go_mem_vcs "`) ||
		!strings.Contains(memoryLibrary[start:], `elab "go_mem_close"`) {
		t.Fatal("missing go_mem_vcs or go_mem_close")
	}
	automation := memoryLibrary[start:]
	for _, tactic := range []string{"grind", "aesop", "exact?", "apply?", "native_decide", "simp_all"} {
		if strings.Contains(automation, tactic) {
			t.Errorf("the automation can reach %s", tactic)
		}
	}
}

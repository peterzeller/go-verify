package main

import (
	"strings"
	"testing"
)

// go_mem_quick, the built-in automation for every proof, takes only
// directed steps: it must never reach an open-ended proof search.
func TestQuickAutomationHasNoSearch(t *testing.T) {
	start := strings.Index(memoryLibrary, `macro "go_mem_quick "`)
	if start < 0 {
		t.Fatal("missing go_mem_quick")
	}
	quick := memoryLibrary[start:]
	for _, tactic := range []string{"grind", "aesop", "exact?", "apply?", "native_decide", "simp_all"} {
		if strings.Contains(quick, tactic) {
			t.Errorf("go_mem_quick can reach %s", tactic)
		}
	}
}

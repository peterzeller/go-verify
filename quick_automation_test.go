package main

import (
	"strings"
	"testing"
)

// go_mem_quick, the built-in automation for every proof, takes only
// directed steps: it must never reach an open-ended proof search.
func TestQuickAutomationHasNoSearch(t *testing.T) {
	// go_mem_quick runs go_mem_prepare and then go_mem_finish, which follow
	// one another near the end of the library. The scan to the end also
	// covers go_mem_vcs, which states named goals without any search.
	start := strings.Index(memoryLibrary, `macro "go_mem_prepare "`)
	if start < 0 || !strings.Contains(memoryLibrary[start:], `macro "go_mem_finish"`) ||
		!strings.Contains(memoryLibrary[start:], `macro "go_mem_quick "`) {
		t.Fatal("missing go_mem_prepare, go_mem_finish or go_mem_quick")
	}
	quick := memoryLibrary[start:]
	for _, tactic := range []string{"grind", "aesop", "exact?", "apply?", "native_decide", "simp_all"} {
		if strings.Contains(quick, tactic) {
			t.Errorf("go_mem_quick can reach %s", tactic)
		}
	}
}

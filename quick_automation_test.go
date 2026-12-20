package main

import (
	"strings"
	"testing"
)

// go_auto_quick must stay free of proof search so that saved proofs check
// quickly. Search belongs in go_search, which go_auto runs on leftovers.
func TestQuickAutomationHasNoSearch(t *testing.T) {
	start := strings.Index(library, `macro "go_auto_quick "`)
	if start < 0 {
		t.Fatal("missing go_auto_quick")
	}
	end := strings.Index(library[start:], "\n))\n")
	if end < 0 {
		t.Fatal("unterminated go_auto_quick")
	}
	body := library[start : start+end]
	for _, tactic := range []string{"grind", "aesop", "exact?", "apply?", "decide +kernel", "native_decide"} {
		if strings.Contains(body, tactic) {
			t.Errorf("go_auto_quick uses %s", tactic)
		}
	}
	if !strings.Contains(library, "go_auto_quick $prog:term\n  all_goals go_search") {
		t.Error("go_auto must run go_auto_quick before go_search")
	}
}

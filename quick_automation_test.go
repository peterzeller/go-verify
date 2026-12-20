package main

import (
	"strings"
	"testing"
)

// The shared pipeline takes its search steps as parameters, so
// go_auto_quick, which passes `fail`, runs no proof search at all.
func TestQuickAutomationHasNoSearch(t *testing.T) {
	macro := func(name string) string {
		start := strings.Index(library, `"`+name+` "`)
		if start < 0 {
			t.Fatalf("missing %s", name)
		}
		end := strings.Index(library[start:], "\n\n")
		if end < 0 {
			t.Fatalf("unterminated %s", name)
		}
		return library[start : start+end]
	}
	pipeline, quick := macro("go_pipeline"), macro("go_auto_quick")
	for _, tactic := range []string{"grind", "aesop", "exact?", "apply?", "native_decide"} {
		if strings.Contains(pipeline, tactic) || strings.Contains(quick, tactic) {
			t.Errorf("go_auto_quick can reach %s", tactic)
		}
	}
	if !strings.Contains(quick, "go_pipeline $prog:term (fail) (fail)") {
		t.Errorf("go_auto_quick must disable both search steps: %s", quick)
	}
}

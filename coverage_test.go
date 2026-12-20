package main

import (
	"fmt"
	"sort"
	"strings"
	"testing"
)

// openProofs lists the saved proofs that do not close yet on the typed heap
// model, keyed by example directory and function ("root" is the repository
// package). docs/coverage.md gives the same list for readers. A test of a
// listed proof checks that it is still unproved, so a proof that closes fails
// its test until the entry leaves both lists.
var openProofs = map[string]string{
	"root/appendToken":        "go_mem_quick leaves the capacity case of append open",
	"root/parser.pop":         "go_mem_quick leaves at < len(toks) - 1 open",
	"root/parser.eat":         "go_mem_quick exceeds the heartbeat limit",
	"root/scanTokens":         "the value-model proof was not ported, and extern contracts are not linked",
	"tokenstream/assemble":    "the value-model proof of the test loop was not ported",
	"aliases/AppendInPlace":   "go_mem_quick does not relate the appended view to the original backing",
	"allocation/Collect":      "go_mem_quick does not carry the buffer invariant across growth",
	"flow/Contains":           "go_mem_quick does not close the early exit of the loop",
	"flow/Find":               "go_mem_quick does not close the break path of the loop",
	"flow/Repeat":             "go_mem_quick does not close the loop over a growing result",
	"helper/Min":              "go_mem_quick does not combine the helper's postcondition with the measure",
	"ownership/Collect":       "go_mem_quick does not carry the owned buffer across Push",
	"ownership/Pair":          "needs a case split on preserved or newly owned storage",
	"ownership/ReadThenWrite": "needs a case split on preserved or newly owned storage",
	"ownership/Reset":         "needs a case split on preserved or newly owned storage",
	"ownership/Reuse":         "needs a case split on preserved or newly owned storage",
	"values/FirstPoint":       "go_mem_quick does not instantiate the higher-order predicate",
	"values/MoveAll":          "go_mem_quick does not close the per-element update invariant",
	"docs/Replace":            "the worked proof in the style guide still uses value-model steps",
}

// proves runs f, which proves key, and expects a verified result. A listed
// open proof must instead stay unproved.
func proves(t *testing.T, key string, f func()) {
	t.Helper()
	reason, open := openProofs[key]
	if !open {
		expect(t, verified, "", f)
		return
	}
	d := diagnose(f)
	switch d.status {
	case verified:
		t.Fatalf("%s now proves: remove it from openProofs and docs/coverage.md", key)
	case unproved:
		t.Logf("open proof %s: %s", key, reason)
	default:
		t.Fatalf("open proof %s (%s): expected UNPROVED, got %d: %s", key, reason, d.status, d.text)
	}
}

// ran runs the CLI and turns a nonzero status into a diagnostic.
func ran(args ...string) func() {
	return func() {
		if status := run(args); status != verified {
			panic(diagnostic{status, strings.Join(args, " ")})
		}
	}
}

// checked turns open results of check into an unproved diagnostic.
func checked(c *checker, name string) func() {
	return func() {
		if open := c.check(name); len(open) != 0 {
			panic(diagnostic{unproved, fmt.Sprint(open)})
		}
	}
}

func TestCoverageList(t *testing.T) {
	doc := contents(t, "docs/coverage.md")
	var keys []string
	for key := range openProofs {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	for _, key := range keys {
		if !strings.Contains(doc, "`"+key+"`") {
			t.Errorf("docs/coverage.md does not list the open proof %s", key)
		}
	}
	if n := strings.Count(doc, "| `"); n != len(keys) {
		t.Errorf("docs/coverage.md has %d open-proof rows, openProofs has %d", n, len(keys))
	}
}

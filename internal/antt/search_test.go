package antt

import (
	"fmt"
	"go/token"
	"go/types"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

// attemptHoles prepares a search with n holes, of which every third gets a
// term that the stand-in for antt refuses.
func attemptHoles(n int, check func(int, string) (string, bool)) (*search, map[string]filling) {
	s := newSearch("", "", Options{Deadline: time.Now().Add(time.Minute), Workers: 3}, check)
	attempt := map[string]filling{}
	var holes []string
	for i := range n {
		name := fmt.Sprintf("hole%d", i)
		s.position[name] = i
		holes = append(holes, "?"+name)
		term := "good"
		if i%3 == 0 {
			term = "bad"
		}
		attempt[name] = filling{term: term + " FACTS STEPS", steps: "7"}
	}
	s.outline = "pub conditions : C\npub conditions = (" + strings.Join(holes, ", ") + ")\n"
	return s, attempt
}

// Each run reports only its first error, as antt can, and the workers share
// the holes. The accepted terms are the right ones all the same.
func TestTryAttempt(t *testing.T) {
	var busy [3]atomic.Bool
	s, attempt := attemptHoles(40, func(worker int, text string) (string, bool) {
		if busy[worker].Swap(true) {
			t.Error("two runs share the module of a worker")
		}
		defer busy[worker].Store(false)
		if strings.Contains(text, "?") || !strings.Contains(text, "axiom "+Skipped) {
			t.Error("a candidate has open holes")
		}
		for i, line := range strings.Split(text, "\n") {
			if at := strings.Index(line, "bad () steps 7"); at >= 0 {
				return fmt.Sprintf("src/Attempt/worker%d.antt:%d:%d: NoProofFound: no", worker, i+1, at+1), true
			}
		}
		return "", true
	})
	s.try(attempt)
	for name, i := range s.position {
		if _, ok := s.filled[name]; ok != (i%3 != 0) {
			t.Errorf("%s: accepted %v", name, ok)
		}
	}
}

// One term that takes too long doesn't lose the others.
func TestTrySlowTerm(t *testing.T) {
	s, attempt := attemptHoles(12, func(_ int, text string) (string, bool) {
		return "", !strings.Contains(text, "bad")
	})
	s.try(attempt)
	if len(s.filled) != 8 {
		t.Fatalf("accepted %d terms, want 8", len(s.filled))
	}
}

// The caller of the search can report a failure of a run.
func TestTryFailure(t *testing.T) {
	s, attempt := attemptHoles(12, func(int, string) (string, bool) { panic("no antt") })
	defer func() {
		if err := recover(); err != "no antt" {
			t.Fatalf("got %v", err)
		}
		if len(s.idle) != cap(s.idle) {
			t.Fatal("a worker is lost")
		}
	}()
	s.try(attempt)
}

// If two closers prove a hole in the same round, the first one counts.
func TestTryOrder(t *testing.T) {
	s := newSearch("pub conditions : C\npub conditions = ?hole\n", "", Options{Deadline: time.Now().Add(time.Minute), Workers: 3}, func(int, string) (string, bool) { return "", true })
	s.try(map[string]filling{"hole": {term: "first"}}, map[string]filling{"hole": {term: "second"}})
	if got := s.filled["hole"].term; got != "first" {
		t.Fatalf("kept the %s term", got)
	}
}

// What antt says about a refused term decides what the search does next and
// what it tells the user.
func TestLearn(t *testing.T) {
	integer := func(name string, kind types.BasicKind) *types.Var {
		return types.NewParam(token.NoPos, nil, name, types.Typ[kind])
	}
	for name, tc := range map[string]struct {
		message   string
		retry     bool
		exhausted bool
		why       string
	}{
		"no arithmetic": {"`omega` does not read the entry `start.writes`, whose type is `Loc`", true, false, "nothing that"},
		"goal unread":   {"`omega` does not read the goal: it is a path", false, true, "nothing that"},
		"nothing found": {"`grind` found no proof of `a ≡ b`.", false, true, "nothing that"},
		"own limit":     {"`grind` stopped at its own limit of 100000 steps, so the goal may hold", false, false, "--thorough"},
		"broke off":     {"`omega` broke off: the call's work took more than 100000 steps", false, false, "--thorough"},
		"values": {
			"`omega`: a listed rule proves the goal from `a ≡ b` and that does not follow from what it read. All of that holds, and it fails, at `(eval args.x).val` = 7, `args.x.val` = 18446744073709551614, `args.b.val` = 255, `args.s.val` = 255, `down (to_int args.x)` = 2, `args.xs.size` = 3, and 0 for every other atom. ",
			false, true, "at x = -2, b = 255, s = -1, len(list) = 3",
		},
		"values of terms only": {"`omega`: the goal does not follow from what it read. All of that holds, and the goal fails, at `f args.x.val` = 3. ", false, true, "another clause"},
		"doubtful values": {
			"`omega`: the goal does not follow from what it read. All of that holds, and the goal fails, at `args.x.val` = 3. These values may be no real counterexample: `omega` takes `f x` for a number of its own", false, true, "another clause",
		},
	} {
		t.Run(name, func(t *testing.T) {
			s := newSearch("", "", Options{Workers: 1}, nil)
			s.inputs = map[string]*types.Var{
				"args.x": integer("x", types.Int), "args.b": integer("b", types.Uint8), "args.s": integer("s", types.Int8),
				"args.xs": types.NewParam(token.NoPos, nil, "list", types.NewSlice(types.Typ[types.Int])),
			}
			n := &note{exhausted: map[string]bool{}, unread: map[string]bool{}}
			s.notes["hole"] = n
			f, retry := s.learn("hole", filling{"omega (FACTS) STEPS", []string{"requires", "start.writes"}, "7", "closer"}, tc.message)
			if retry != tc.retry || retry && f.String() != "omega (requires) steps 7" || n.exhausted["closer"] != tc.exhausted {
				t.Fatalf("retry %v with %s, exhausted %v", retry, f, n.exhausted)
			}
			if why := n.why(false); !strings.Contains(why, tc.why) {
				t.Fatalf("got the reason %q", why)
			}
		})
	}
	late := &note{late: true, limited: true}
	if why := late.why(false); !strings.Contains(why, "--search-time") {
		t.Fatalf("got the reason %q", why)
	}
	if why := (&note{limited: true}).why(true); strings.Contains(why, "--thorough") {
		t.Fatalf("a thorough search suggests itself: %q", why)
	}
}

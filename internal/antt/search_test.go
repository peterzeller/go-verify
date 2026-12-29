package antt

import (
	"fmt"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

// attemptHoles prepares a search with n holes, of which every third gets a
// term that the stand-in for antt refuses.
func attemptHoles(n int, check func(int, string) (string, bool)) (*search, map[string]filling) {
	const workers = 3
	s := &search{check: check, deadline: time.Now().Add(time.Minute), filled: map[string]filling{}, position: map[string]int{}, idle: make(chan int, workers)}
	for i := range workers {
		s.idle <- i
	}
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

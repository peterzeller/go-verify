package main

import (
	"fmt"
	"maps"
	"os"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"
)

type leanInterval struct{ start, end time.Time }

// Calls from independent checkers can overlap and finish out of order.
// Count each instant spent waiting for at least one Lean process once.
func leanElapsed(calls []leanInterval) time.Duration {
	slices.SortFunc(calls, func(a, b leanInterval) int { return a.start.Compare(b.start) })
	var elapsed time.Duration
	var end time.Time
	for _, call := range calls {
		if !call.end.After(end) {
			continue
		}
		if call.start.After(end) {
			end = call.start
		}
		elapsed += call.end.Sub(end)
		end = call.end
	}
	return elapsed
}

func TestLeanElapsed(t *testing.T) {
	if got := leanElapsed(nil); got != 0 {
		t.Fatalf("no calls took %v", got)
	}
	span := func(start, end int64) leanInterval {
		return leanInterval{time.Unix(start, 0), time.Unix(end, 0)}
	}
	// The first three overlap from 1 to 7, then no call runs until 10.
	calls := []leanInterval{span(2, 3), span(1, 5), span(4, 7), span(10, 12)}
	if got := leanElapsed(calls); got != 8*time.Second {
		t.Fatalf("elapsed %v, want 8s", got)
	}
}

// Only the root package runs Lean. Count failed proof attempts too, and
// exclude the time a long-lived model worker spends waiting for Go.
func TestMain(m *testing.M) {
	path := os.Getenv("GOVERIFY_TIMINGS")
	if path == "" {
		os.Exit(m.Run())
	}
	type stat struct {
		count int
		total time.Duration
	}
	var mu sync.Mutex
	var calls []leanInterval
	stats := make(map[string]stat)
	recordLeanTime = func(stage string, start time.Time) {
		end := time.Now()
		mu.Lock()
		defer mu.Unlock()
		calls = append(calls, leanInterval{start, end})
		s := stats[stage]
		s.count++
		s.total += end.Sub(start)
		stats[stage] = s
	}
	start := time.Now()
	code := m.Run()
	elapsed := time.Since(start)

	var report strings.Builder
	fmt.Fprintln(&report, "### Root package test times")
	fmt.Fprintln(&report, "\n| Lean operation | Calls | Cumulative seconds |\n| --- | ---: | ---: |")
	for _, stage := range slices.Sorted(maps.Keys(stats)) {
		s := stats[stage]
		fmt.Fprintf(&report, "| %s | %d | %.3f |\n", stage, s.count, s.total.Seconds())
	}
	fmt.Fprintf(&report, "\nTests took %.3fs, including %.3fs waiting for Lean. Overlapping calls count once here.\n",
		elapsed.Seconds(), leanElapsed(calls).Seconds())
	fmt.Print(report.String())
	if err := os.WriteFile(path, []byte(report.String()), 0600); err != nil {
		fmt.Fprintln(os.Stderr, "Writing test timings:", err)
	}
	os.Exit(code)
}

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

// Only the root package runs antt. Count failed proof attempts too.
func TestMain(m *testing.M) {
	// Exercise clean checks without touching the developer's persistent build.
	// Integration tests opt in with a private cache.
	if err := os.Setenv("GOVERIFY_CACHE", "off"); err != nil {
		panic(err)
	}
	// Models and single library files share one cache for the whole run.
	runTests := m.Run
	if os.Getenv("ANTT_CACHE_DIR") == "" {
		dir, err := os.MkdirTemp("", "go-verify-tests-")
		if err != nil {
			panic(err)
		}
		if err := os.Setenv("ANTT_CACHE_DIR", dir); err != nil {
			panic(err)
		}
		runTests = func() int {
			defer os.RemoveAll(dir)
			return m.Run()
		}
	}
	path := os.Getenv("GOVERIFY_TIMINGS")
	if path == "" {
		os.Exit(runTests())
	}
	type stat struct {
		count int
		total time.Duration
	}
	var mu sync.Mutex
	stats := make(map[string]stat)
	recordTime = func(stage string, start time.Time) {
		elapsed := time.Since(start)
		mu.Lock()
		defer mu.Unlock()
		s := stats[stage]
		s.count++
		s.total += elapsed
		stats[stage] = s
	}
	start := time.Now()
	code := runTests()
	elapsed := time.Since(start)

	var report strings.Builder
	fmt.Fprintln(&report, "### Root package test times")
	fmt.Fprintln(&report, "\n| Stage | Calls | Seconds |\n| --- | ---: | ---: |")
	var total time.Duration
	for _, stage := range slices.Sorted(maps.Keys(stats)) {
		s := stats[stage]
		total += s.total
		fmt.Fprintf(&report, "| %s | %d | %.3f |\n", stage, s.count, s.total.Seconds())
	}
	fmt.Fprintf(&report, "\nTests took %.3fs, of which %.3fs waiting for antt.\n", elapsed.Seconds(), total.Seconds())
	fmt.Print(report.String())
	if err := os.WriteFile(path, []byte(report.String()), 0600); err != nil {
		fmt.Fprintln(os.Stderr, "Writing test timings:", err)
	}
	os.Exit(code)
}

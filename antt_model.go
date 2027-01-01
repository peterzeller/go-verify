package main

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/peterzeller/go-verify/internal/antt"
	"github.com/peterzeller/go-verify/internal/ir"
)

// An anttModel runs the antt model of a program on concrete inputs. antt
// computes the reply to each request in a process of its own, which takes
// about a tenth of a second once the library is in its cache.
type anttModel struct {
	project *anttProject
	name    string
	layouts []antt.Growth
	bound   uint64 // the capacities that requests bring along
}

// modelProject is a directory for the modules of several models.
func modelProject(dir string) *anttProject {
	home := anttHome()
	p := &anttProject{dir: dir, tool: anttTool(home)}
	if base := cacheBase(); base != "" {
		p.cache = filepath.Join(base, "go-verify", "antt-v1", "models")
	}
	p.install(home)
	return p
}

// newAnttModel writes the modules of a program and has antt check them.
func newAnttModel(p *anttProject, program *ir.Program, links antt.Links) (*anttModel, error) {
	p.models++
	name := fmt.Sprintf("model%d", p.models)
	for module, text := range antt.Runnable(program, links, name) {
		writeChanged(p.path("Generated", module), text)
	}
	p.list()
	if ok, out := p.run(p.path("Generated", "run_"+name), "--no-advice"); !ok {
		return nil, fmt.Errorf("the model of %s: %s", name, anttNoise.ReplaceAllString(out, ""))
	}
	return &anttModel{project: p, name: name, layouts: antt.Layouts(program, links), bound: 32}, nil
}

func (m *anttModel) Close() {}

// The kinds of replies and of problems with loop contracts, by the numbers of
// antt/src/GV/Runner.antt
var (
	replyKinds = []string{"ok", "failed", "unsafe-pre", "unsafe-post", "discarded", "panic", "unreachable", "assertion", "fuel", "unsupported", "partial", "decode", "growth"}
	issueKinds = []string{"", "unsupported", "unsafe-invariant", "invariant", "unsafe-measure", "decreases"}
)

func (m *anttModel) Exchange(req, response any, timeout time.Duration) error {
	reply, ok := response.(*modelReply)
	words, isWords := req.([]uint64)
	if !ok || !isWords || len(words) == 0 || words[0] != 0 {
		return fmt.Errorf("unexpected request %T", req)
	}
	deadline := time.Now().Add(timeout)
	for {
		numbers, err := m.ask(slices.Concat(m.capacities(), words[1:]), deadline)
		if err != nil {
			return err
		}
		if len(numbers) < 3 || numbers[0] >= uint64(len(replyKinds)) || numbers[1] >= uint64(len(issueKinds)) {
			return fmt.Errorf("unexpected reply from the model: %v", numbers)
		}
		*reply = modelReply{Kind: replyKinds[numbers[0]], Issue: issueKinds[numbers[1]], Iteration: int(numbers[2]), Output: numbers[3:]}
		if reply.Kind != "growth" || m.exhausted() {
			return nil
		}
		m.bound *= 4
	}
}

// capacities lists what the Go runtime chooses when append needs room, for
// each old capacity and length that one append can lead to.
func (m *anttModel) capacities() []uint64 {
	table := []uint64{0}
	for _, g := range m.layouts {
		// []byte("") allocates no memory.
		table = append(table, g.Layout, 0, 0, 0)
		table[0]++
		for need := uint64(1); need <= m.bound; need++ {
			from := uint64(0)
			if g.Most != 0 && g.Most < need {
				from = need - g.Most
			}
			for old := from; old < need; old++ {
				if capacity, ok := runtimeCapacity(g.Layout, old, need); ok {
					table = append(table, g.Layout, old, need, capacity)
					table[0]++
				}
			}
		}
	}
	return table
}

// mostPairs is the largest bound for an append of any number of elements,
// whose table grows with the square of the bound.
const mostPairs = 128

func (m *anttModel) exhausted() bool {
	return len(m.layouts) == 0 || m.bound >= 4096 || m.bound >= mostPairs && slices.ContainsFunc(m.layouts, func(g antt.Growth) bool { return g.Most == 0 })
}

func (m *anttModel) ask(words []uint64, deadline time.Time) ([]uint64, error) {
	name := "ask_" + m.name
	path := m.project.path("Generated", name)
	_, err := os.Stat(path)
	write(path, antt.Request(m.name, words))
	if err != nil {
		m.project.list()
	}
	ctx, cancel := context.WithDeadline(context.Background(), deadline)
	defer cancel()
	return m.project.compute(ctx, path, "reply")
}

// compute has antt evaluate a list of numbers that a module defines.
func (p *anttProject) compute(ctx context.Context, path, name string) ([]uint64, error) {
	rel, err := filepath.Rel(p.dir, path)
	must(err)
	cmd := exec.CommandContext(ctx, p.tool, "nf", rel, name)
	cmd.Dir = p.dir
	cmd.Env = p.env()
	var out, problem bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &problem
	err = cmd.Run()
	if ctx.Err() != nil {
		return nil, ctx.Err()
	}
	if err != nil {
		return nil, fmt.Errorf("antt nf: %w\n%s%s", err, problem.String(), out.String())
	}
	return numberList(out.String())
}

// numberList reads a list as antt prints it, 1 ∷ 2 ∷ [].
func numberList(text string) ([]uint64, error) {
	words := strings.Split(text, "∷")
	out := make([]uint64, len(words)-1)
	for i := range out {
		n, err := strconv.ParseUint(strings.TrimSpace(words[i]), 10, 64)
		if err != nil {
			return nil, fmt.Errorf("the model doesn't end with numbers: %.300s", text)
		}
		out[i] = n
	}
	if strings.TrimSpace(words[len(out)]) != "[]" {
		return nil, fmt.Errorf("the model doesn't end with numbers: %.300s", text)
	}
	return out, nil
}

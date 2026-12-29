package antt

import (
	"cmp"
	"go/types"
	"maps"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/peterzeller/go-verify/internal/ir"
)

// A closer is a term that may fill a hole. FACTS stands for what is known at
// the hole, SIZES for the bounds of the slices among the inputs, EQUATIONS for
// what recursive definitions unfold to, GIVEN for the last premise, and STEPS
// for the limit of a call. The kinds are those of the holes that it is for, or
// none for all.
type closer struct {
	term  string
	kinds string
}

// The first one that antt accepts is written into the proof. Cheap ones and
// those that close most holes come first.
var closers = []closer{
	{"grind only (routine, FACTS) STEPS", ""},
	{"omega (words, text_len_is, FACTS) STEPS", ""},
	{"grind only (routine, words, smaller_is, EQUATIONS, FACTS) STEPS", ""},
	{"omega (wrap, FACTS) STEPS", ""},
	{"unfold machine in grind only (routine, FACTS) STEPS", "ensures assert requires"},
	{"grind only (keyed, FACTS) STEPS", "ensures safe assert requires defined"},
	{"grind only (words, text_len_is, collections, FACTS) STEPS", ""},
	{"grind only (words, item_same, item_other, FACTS) STEPS", "ensures assert invariant_start invariant_next"},
	{"λ x. grind only (maps, collections, or_comm, FACTS) STEPS", "ensures assert"},
	{"grind only (auto, maps, FACTS) STEPS", "ensures assert requires"},
	{"grind only (auto, parts, FACTS) STEPS", ""},
	{"grind only (auto, products, FACTS) STEPS", ""},
	{"grind only (routine, parts, FACTS, SIZES) STEPS", ""},
	{"unfold at_index in grind only (routine, parts, FACTS) STEPS", "ensures assert requires"},
	{"unfold at_index in simp (placed) STEPS", "ensures assert"},
	{"unfold machine without in bits_ext (simp maps STEPS)", "ensures assert"},
	{"unfold capacity lit in refl", "ensures assert requires"},
	{"unfold machine in bits_ext (grind only (ap (λ x. x.val) GIVEN) STEPS)", "ensures assert"},
	{"unfold machine len text_len to_int arrays in grind only (Z.linear, FACTS) STEPS", ""},
	{"unfold machine len text_len to_int arrays in grind_qf only (FACTS) STEPS", ""},
	{"unfold machine len text_len arrays in cc (FACTS) STEPS", "ensures assert"},
	{"unfold arrays in grind only (routine, FACTS) STEPS", ""},
	{"unfold constants in grind only (lookup, FACTS) STEPS", "ensures assert requires"},
	{"λ x. unfold literals in grind only (collections, or_comm) STEPS", "ensures assert"},
	{"λ x. omega collections STEPS", "ensures assert"},
	{"grind only (equal_words, wrap, FACTS) STEPS", "ensures assert requires"},
	{"unfold literals in grind only (written, Z.linear) STEPS", "defined safe assert requires"},
	{"unfold literals in grind only (auto, maps, written, collections, FACTS) STEPS", "ensures assert requires"},
	{"grind (routine) STEPS", ""},
}

// These only compute, so they fail at once. The others can take long to give
// up on a claim about constants.
var computing = []closer{
	{"unfold constants in refl", ""},
	{"unfold literals in simp written STEPS", ""},
}

// efforts are the steps that one call may take. A call that fails uses up its
// steps, about 10 s for the default of antt, which is the last effort. Most
// proofs need few, so all closers have a turn with few steps first.
var efforts = []string{"100000", "1000000", ""}

// tiers match the facts to leave out at first in proofs about owning
// definitions. There, grind can stop early if it has many facts about memory:
// it finds more with fewer of them.
var tiers = []*regexp.Regexp{
	regexp.MustCompile(`^(can_read|reads_old|writes_old|start\.reads|exists)\b|\.keep_|^returned`),
	regexp.MustCompile(`^(can_read|reads_old|writes_old|start\.reads|exists)\b|\.keep_`),
}

// Search looks for a proof: it starts with the outline and tries the closers
// on its holes. The function check runs antt on a candidate, where holes are
// allowed, and returns its output, or false if it didn't finish in the time
// that it gives a run. It is called for several workers at once, and each has
// a module of its own under Attempt. No run starts after the deadline. Nothing
// trusts the search: a proof that it finds is checked like a saved one. It
// returns the best candidate and the holes that are left. A quick search keeps
// facts that the proof doesn't need.
func Search(p *ir.Program, key string, deadline time.Time, quick bool, workers int, check func(worker int, proof string) (string, bool)) (string, []Hole) {
	outline, holes, defs := outlined(p)
	var sizes []string
	for i := range p.Signature.Params().Len() {
		if _, ok := p.Signature.Params().At(i).Type().Underlying().(*types.Slice); ok {
			name := "args." + inputName(p.Contract, i)
			sizes = append(sizes, "sizes "+name, "nil_empty "+name)
		}
	}
	s := &search{outline: outline, uses: defs.generated(key), check: check, deadline: deadline, filled: map[string]filling{}, position: map[string]int{}, idle: make(chan int, workers)}
	for i := range workers {
		s.idle <- i
	}
	for i, h := range holes {
		s.position[h.Name] = i
	}
	var steps string // of the current effort
	// attempts fills the open holes that pass the test with a closer.
	attempts := func(c closer, test func(string) bool) map[string]filling {
		attempt := map[string]filling{}
		for _, h := range holes {
			if _, ok := s.filled[h.Name]; ok || !test(h.Name) || c.kinds != "" && !slices.Contains(strings.Fields(c.kinds), h.Kind) {
				continue
			}
			last := h.Facts[len(h.Facts)-1]
			if strings.Contains(c.term, "GIVEN") && !strings.HasPrefix(last, "given") {
				continue
			}
			if strings.Contains(c.term, "EQUATIONS") && len(defs.equations) == 0 || strings.Contains(c.term, "parts, FACTS, SIZES") && len(sizes) == 0 {
				continue
			}
			if steps != efforts[0] && !strings.Contains(c.term, "STEPS") {
				continue // it had its turn
			}
			facts, term := h.Facts, strings.NewReplacer("GIVEN", last, "EQUATIONS", strings.Join(defs.equations, ", ")).Replace(c.term)
			if strings.Contains(term, "SIZES") {
				facts, term = slices.Concat(facts, sizes), strings.ReplaceAll(term, ", SIZES", "")
			}
			attempt[h.Name] = filling{term, facts, steps}
		}
		return attempt
	}
	all := func(string) bool { return true }
	for _, steps = range efforts {
		if len(s.filled) == len(holes) {
			break
		}
		if defs.owns {
			for _, distant := range tiers {
				attempt := attempts(closers[0], all)
				for name, f := range attempt {
					f.facts = slices.DeleteFunc(slices.Clone(f.facts), distant.MatchString)
					attempt[name] = f
				}
				s.try(attempt)
			}
		}
		s.try(attempts(closers[0], all))
		for _, c := range computing {
			s.try(attempts(c, all))
		}
		// Ask for all closers that first_of can hold in one run, and then which
		// one it was. An accepted call takes much less time than a refused one.
		calls := map[string][]string{}
		for _, c := range closers[1:] {
			if c.call() {
				for name, f := range attempts(c, all) {
					calls[name] = append(calls[name], f.String())
				}
			}
		}
		some := map[string]filling{}
		for name, terms := range calls {
			some[name] = filling{term: "first_of (" + strings.Join(terms, ", ") + ")"}
		}
		s.try(some)
		found := map[string]filling{}
		for name := range some {
			if f, ok := s.filled[name]; ok {
				found[name] = f
				delete(s.filled, name)
			}
		}
		for _, c := range closers[1:] {
			if c.call() {
				s.try(attempts(c, func(name string) bool { _, ok := found[name]; return ok }))
			}
		}
		for name, f := range found {
			// It needs what the calls share, or there was no time.
			if _, ok := s.filled[name]; !ok {
				s.filled[name] = f
			}
		}
		for _, c := range closers[1:] {
			if !c.call() {
				s.try(attempts(c, all))
			}
		}
	}
	if !quick && len(s.filled) == len(holes) {
		s.shorten()
	}
	s.settle()
	proof, _ := fill(outline, s.uses, s.filled)
	return proof, slices.DeleteFunc(slices.Clone(holes), func(h Hole) bool { _, ok := s.filled[h.Name]; return ok })
}

// call reports whether the term is the call of a tactic, as first_of asks.
func (c closer) call() bool {
	return strings.HasPrefix(c.term, "grind") || strings.HasPrefix(c.term, "omega")
}

type filling struct {
	term  string
	facts []string
	steps string // the limit of each call, or none for the default
}

func (f filling) String() string {
	term := strings.ReplaceAll(f.term, " STEPS", "")
	if f.steps != "" {
		term = strings.ReplaceAll(f.term, "STEPS", "steps "+f.steps)
	}
	facts := strings.Join(f.facts, ", ")
	if facts == "" {
		return strings.NewReplacer(", FACTS", "", "FACTS", "()").Replace(term)
	}
	return strings.ReplaceAll(term, "FACTS", facts)
}

type search struct {
	outline, uses string
	check         func(int, string) (string, bool)
	deadline      time.Time
	filled        map[string]filling
	position      map[string]int // of each hole in the outline
	idle          chan int       // the workers without a task
}

// try keeps the terms of the attempt that antt accepts. It divides the holes
// among the workers.
func (s *search) try(attempt map[string]filling) {
	names := slices.SortedFunc(maps.Keys(attempt), func(a, b string) int {
		return cmp.Compare(s.position[a], s.position[b])
	})
	if len(names) == 0 {
		return
	}
	size := min(maxHoles, (len(names)+cap(s.idle)-1)/cap(s.idle))
	var wait sync.WaitGroup
	var lock sync.Mutex
	var failed any
	for part := range slices.Chunk(names, size) {
		wait.Go(func() {
			worker := <-s.idle
			defer func() { s.idle <- worker }()
			defer func() { // the caller reports the error
				if err := recover(); err != nil {
					lock.Lock()
					defer lock.Unlock()
					failed = err
				}
			}()
			accepted := s.accepted(worker, part, attempt)
			lock.Lock()
			defer lock.Unlock()
			for _, name := range accepted {
				s.filled[name] = attempt[name]
			}
		})
	}
	wait.Wait()
	if failed != nil {
		panic(failed)
	}
}

// accepted are the holes among names whose terms antt accepts. An error can
// hide others, so the rest is checked again until antt has no complaint.
func (s *search) accepted(worker int, names []string, attempt map[string]filling) []string {
	names = slices.Clone(names)
	for range maxRounds {
		if len(names) == 0 || time.Now().After(s.deadline) {
			return nil
		}
		some := map[string]filling{}
		for _, name := range names {
			some[name] = attempt[name]
		}
		text, spans := fill(s.outline, s.uses, some)
		text, spans = skip(text, spans, some)
		out, done := s.check(worker, text)
		if !done {
			// One of the terms takes too long. Find the others.
			if len(names) == 1 {
				return nil
			}
			half := len(names) / 2
			return append(s.accepted(worker, names[:half], attempt), s.accepted(worker, names[half:], attempt)...)
		}
		refused, ok := refusals(out, text, spans)
		if !ok {
			return nil
		}
		if len(refused) == 0 {
			return names
		}
		names = slices.DeleteFunc(names, func(name string) bool { return refused[name] })
	}
	return nil
}

// settle checks the proof as it will be saved, with all terms together and the
// default steps, and opens the holes that antt refuses.
func (s *search) settle() {
	for name, f := range s.filled {
		f.steps = ""
		s.filled[name] = f
	}
	for range maxRounds {
		if time.Now().After(s.deadline) {
			return
		}
		text, spans := fill(s.outline, s.uses, s.filled)
		out, done := s.check(0, text)
		refused, ok := refusals(out, text, spans)
		if !done || !ok || len(refused) == 0 {
			return
		}
		for name := range refused {
			delete(s.filled, name)
		}
	}
}

const maxRounds = 30

// Skipped is an axiom that candidates use for the holes that they are not
// about, since antt prints each hole with its context, which takes longer than
// checking a term. The result of a search doesn't have it.
const Skipped = "skipped"

func skip(text string, spans []span, attempt map[string]filling) (string, []span) {
	const axiom = "axiom " + Skipped + " {ℓ} : (A : Type ℓ) → A\n\n"
	start := len(text) // of the first declaration
	if m := firstDeclaration.FindStringIndex(text); m != nil {
		start = m[0]
	}
	var out strings.Builder
	out.WriteString(text[:start] + axiom)
	last := start
	spans = slices.Clone(spans)
	for i, x := range spans {
		out.WriteString(text[last:x.start])
		term := text[x.start:x.end]
		if _, ok := attempt[x.name]; !ok {
			term = "(" + Skipped + " _)"
		}
		spans[i].start, last = out.Len(), x.end
		out.WriteString(term)
		spans[i].end = out.Len()
	}
	out.WriteString(text[last:])
	return out.String(), spans
}

var firstDeclaration = regexp.MustCompile(`(?m)^(mod _|pub conditions) `)

// maxHoles bounds what one run tries. A refused term means another run for the
// others, and a slow one hides the results of all.
const maxHoles = 12

// shorten drops the facts that a term does not need, for a reader and for the
// time that the proof takes from now on. It drops half of them, then
// quarters and so on, for all holes at once.
func (s *search) shorten() {
	most := 0
	for _, f := range s.filled {
		most = max(most, len(f.facts))
	}
	size := 1
	for size < most {
		size *= 2
	}
	for ; size > 0; size /= 2 {
		for end := most; end > 0; end -= size {
			attempt := map[string]filling{}
			for name, f := range s.filled {
				low, high := max(end-size, 0), min(end, len(f.facts))
				if low < high && strings.Contains(f.term, "FACTS") {
					attempt[name] = filling{f.term, slices.Delete(slices.Clone(f.facts), low, high), f.steps}
				}
			}
			s.try(attempt)
		}
		most = 0
		for _, f := range s.filled {
			most = max(most, len(f.facts))
		}
	}
}

var holeName = regexp.MustCompile(`\?[a-z_]+[0-9]*`)

// span is the text in a candidate that fills a hole.
type span struct {
	name       string
	start, end int
}

func fill(outline, uses string, fillings map[string]filling) (string, []span) {
	var out strings.Builder
	var spans []span
	last := 0
	for _, m := range holeName.FindAllStringIndex(outline, -1) {
		out.WriteString(outline[last:m[0]])
		last = m[1]
		name, term := outline[m[0]+1:m[1]], outline[m[0]:m[1]]
		if f, ok := fillings[name]; ok {
			term = f.String()
			if before := strings.TrimSpace(outline[:m[0]]); !strings.HasSuffix(before, "(") && !strings.HasSuffix(before, ",") && !strings.HasSuffix(before, "=") && !strings.HasSuffix(before, ".") {
				term = "(" + term + ")" // an argument
			}
		}
		spans = append(spans, span{name, out.Len(), out.Len() + len(term)})
		out.WriteString(term)
	}
	out.WriteString(outline[last:])
	head := importing(out.String(), uses) + "\n"
	for i := range spans {
		spans[i].start += len(head)
		spans[i].end += len(head)
	}
	return head + out.String(), spans
}

// complaint matches the class of an error: goals and warnings have none.
var complaint = regexp.MustCompile(`(?m)^(\S+)\.antt:([0-9]+):([0-9]+): [A-Z][A-Za-z]*: `)

// refusals are the holes for which antt refused the candidate's term. An
// error elsewhere leaves open what it thinks of the holes.
func refusals(output, text string, spans []span) (map[string]bool, bool) {
	refused := map[string]bool{}
	lines := strings.SplitAfter(text, "\n")
	for _, m := range complaint.FindAllStringSubmatch(output, -1) {
		line, _ := strconv.Atoi(m[2])
		column, _ := strconv.Atoi(m[3])
		if !strings.Contains(m[1], "Attempt/") || line < 1 || line > len(lines) {
			return nil, false
		}
		at := 0
		for _, l := range lines[:line-1] {
			at += len(l)
		}
		runes := []rune(lines[line-1]) // columns count characters
		at += len(string(runes[:min(max(column-1, 0), len(runes))]))
		i := slices.IndexFunc(spans, func(s span) bool { return s.start <= at && at < s.end })
		if i < 0 {
			return nil, false
		}
		refused[spans[i].name] = true
	}
	return refused, true
}

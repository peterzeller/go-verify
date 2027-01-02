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
// what recursive definitions unfold to, RECORDS for what interface contracts say,
// GIVEN for the last premise, KEY for the proof of what orders a mutex, and STEPS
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
	{"rw KEY (grind only (routine, FACTS) STEPS)", ""},
	{"grind only (wrap, FACTS) STEPS", "order"},
	{"grind only (RECORDS, FACTS) STEPS", ""},
	{"grind only (routine, RECORDS, FACTS) STEPS", ""},
	// These only compute, so they fail at once. The others can take long to
	// give up on a claim about constants.
	{"unfold constants in refl", ""},
	{"it_holds", "ensures assert requires"},
	{"unfold literals in simp written STEPS", ""},
	{"omega (words, text_len_is, FACTS) STEPS", ""},
	{"grind only (routine, words, smaller_is, EQUATIONS, FACTS) STEPS", ""},
	{"omega (wrap, FACTS) STEPS", ""},
	{"simp (eqb_nat, dec_enc) (omega (wrap, FACTS) STEPS)", "ensures assert"},
	{"unfold machine in grind only (routine, FACTS) STEPS", "ensures assert requires"},
	{"grind only (keyed, FACTS) STEPS", "ensures safe assert requires defined"},
	{"grind only (words, text_len_is, collections, FACTS) STEPS", ""},
	{"grind only (routine, words, visited, maps, FACTS) STEPS", ""},
	{"λ i h. grind only (routine, words, visited, maps, h, FACTS) STEPS", "ensures assert invariant_start invariant_next"},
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

// efforts are the steps that one call may take. A call that fails can use up
// its steps, about 10 s for the default of antt. Most proofs need few, so all
// closers have a turn with few steps first. The default is for thorough
// searches: it takes as long as the others together and hardly ever helps.
var efforts = []string{"100000", "1000000", ""}

// tiers match the facts to leave out at first in proofs about owning
// definitions. There, grind can stop early if it has many facts about memory:
// it finds more with fewer of them.
var tiers = []*regexp.Regexp{
	regexp.MustCompile(`^(can_read|reads_old|writes_old|start\.reads|exists)\b|\.keep_|^returned`),
	regexp.MustCompile(`^(can_read|reads_old|writes_old|start\.reads|exists)\b|\.keep_`),
}

// permissions matches facts about who may read and write what. They are never
// about numbers.
var permissions = regexp.MustCompile(`^(can_read|reads_old|writes_old|start\.(reads|writes|apart|part|valid))\b|^can[0-9]*$|\.(owned|gains)\.|\.apart$|\.frame\.(own|heap)$|\.keep_`)

// Options are the limits of a search.
type Options struct {
	Deadline time.Time // no run starts after it
	Workers  int       // runs of antt at the same time
	Quick    bool      // keep facts that the proof doesn't need
	Thorough bool      // go on to the last of the efforts
}

// Search looks for a proof: it starts with the outline and tries the closers
// on its holes. The function check runs antt on a candidate, where holes are
// allowed, and returns its output, or false if it didn't finish in the time
// that it gives a run. It is called for several workers at once, and each has
// a module of its own under Attempt. Nothing trusts the search: a proof that
// it finds is checked like a saved one. It returns the best candidate and the
// holes that are left, with the reason for each.
func Search(p *ir.Program, key string, options Options, check func(worker int, proof string) (string, bool)) (string, []Hole) {
	outline, holes, defs := outlined(p)
	s := newSearch(outline, defs.generated(key), options, check)
	s.concurrent = p.Concurrent
	var sizes []string
	for i := range p.Signature.Params().Len() {
		input, name := p.Signature.Params().At(i), "args."+inputName(p.Contract, i)
		if _, ok := input.Type().Underlying().(*types.Slice); ok {
			sizes = append(sizes, "sizes "+name, "nil_empty "+name)
		}
		s.inputs[name] = input
	}
	for i, h := range holes {
		s.position[h.Name] = i
		s.notes[h.Name] = &note{exhausted: map[string]bool{}, unread: map[string]bool{}}
	}
	records := defs.given.records()
	var steps string // of the current effort
	// attempts fills the open holes with a closer.
	attempts := func(c closer) map[string]filling {
		attempt := map[string]filling{}
		for _, h := range holes {
			if _, ok := s.filled[h.Name]; ok || c.kinds != "" && !slices.Contains(strings.Fields(c.kinds), h.Kind) {
				continue
			}
			last := h.Facts[len(h.Facts)-1]
			if strings.Contains(c.term, "GIVEN") && !strings.HasPrefix(last, "given") {
				continue
			}
			if strings.Contains(c.term, "KEY") && h.key == "" {
				continue
			}
			if strings.Contains(c.term, "visited") && !defs.visits {
				continue
			}
			if strings.Contains(c.term, "EQUATIONS") && len(defs.equations) == 0 || strings.Contains(c.term, "parts, FACTS, SIZES") && len(sizes) == 0 || strings.Contains(c.term, "RECORDS") && len(records) == 0 {
				continue
			}
			if steps != efforts[0] && !strings.Contains(c.term, "STEPS") {
				continue // it had its turn
			}
			// More steps don't help a call that ran out of things to try. The
			// main closer is the exception, since few steps also cost it its
			// last tries.
			if s.notes[h.Name].exhausted[c.term] && c != closers[0] {
				continue
			}
			facts, term := h.Facts, strings.NewReplacer("GIVEN", last, "KEY", h.key, "EQUATIONS", strings.Join(defs.equations, ", "), "RECORDS", strings.Join(records, ", ")).Replace(c.term)
			if strings.Contains(term, "SIZES") {
				facts, term = slices.Concat(facts, sizes), strings.ReplaceAll(term, ", SIZES", "")
			}
			if strings.HasPrefix(term, "omega") {
				facts = slices.DeleteFunc(slices.Clone(facts), func(fact string) bool {
					return permissions.MatchString(fact) || s.notes[h.Name].unread[fact]
				})
			}
			attempt[h.Name] = filling{term, facts, steps, c.term}
		}
		return attempt
	}
	last := len(efforts)
	if !options.Thorough {
		last--
	}
	for _, steps = range efforts[:last] {
		for _, n := range s.notes {
			n.limited = false
		}
		if defs.owns {
			for _, distant := range tiers {
				attempt := attempts(closers[0])
				for name, f := range attempt {
					f.facts = slices.DeleteFunc(slices.Clone(f.facts), distant.MatchString)
					f.closer = "" // it says nothing about the closer with all facts
					attempt[name] = f
				}
				s.try(attempt)
			}
		}
		for next := 0; next < len(closers) && len(s.filled) < len(holes); {
			// If few holes are left, try several closers at once.
			var some []map[string]filling
			for tasks := 0; next < len(closers) && tasks < options.Workers; next++ {
				if attempt := attempts(closers[next]); len(attempt) > 0 {
					some = append(some, attempt)
					tasks += len(attempt)
				}
			}
			s.try(some...)
		}
	}
	if !options.Quick && len(s.filled) == len(holes) {
		s.shorten()
	}
	s.settle()
	proof, _ := fill(outline, s.uses, s.concurrent, s.filled)
	var left []Hole
	for _, h := range holes {
		if _, ok := s.filled[h.Name]; !ok {
			h.Why = s.notes[h.Name].why(options.Thorough)
			left = append(left, h)
		}
	}
	return proof, left
}

// A note is what the refusals say about an open hole.
type note struct {
	exhausted map[string]bool // closers that ran out of things to try
	unread    map[string]bool // facts that omega doesn't read
	limited   bool            // a call of the current effort hit a limit
	late      bool            // some attempt had no time
	values    string          // of the parameters where the goal fails, by what omega knows
}

func (n *note) why(thorough bool) string {
	var why string
	switch {
	case n.late:
		why = "the time ran out. --search-time gives the search more"
	case n.limited && thorough:
		why = "some attempts hit antt's step limit"
	case n.limited:
		why = "some attempts hit the step limit. --thorough raises it"
	default:
		why = "nothing that the search knows applies. The proof may need a lemma, or the contract another clause"
	}
	if n.values != "" {
		why += ".\n    By the facts that omega knows, it fails for example at " + n.values
	}
	return why
}

type filling struct {
	term  string
	facts []string
	steps string // the limit of each call, or none for the default
	// closer is where the term comes from, or empty if it isn't one as such.
	closer string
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
	concurrent    bool // other goroutines see what the function does
	outline, uses string
	check         func(int, string) (string, bool)
	deadline      time.Time
	filled        map[string]filling
	position      map[string]int // of each hole in the outline
	idle          chan int       // the workers without a task

	inputs map[string]*types.Var // the parameters by their names in the proof

	lock  sync.Mutex // for the notes
	notes map[string]*note
}

func newSearch(outline, uses string, options Options, check func(int, string) (string, bool)) *search {
	s := &search{outline: outline, uses: uses, check: check, deadline: options.Deadline, filled: map[string]filling{}, position: map[string]int{}, idle: make(chan int, options.Workers), inputs: map[string]*types.Var{}, notes: map[string]*note{}}
	for i := range options.Workers {
		s.idle <- i
	}
	return s
}

// try keeps the terms that antt accepts. It divides the holes of each attempt
// among the workers. If two attempts close a hole, the first one counts.
func (s *search) try(attempts ...map[string]filling) {
	var wait sync.WaitGroup
	var lock sync.Mutex
	var failed any
	accepted := make([]map[string]filling, len(attempts))
	for i, attempt := range attempts {
		accepted[i] = map[string]filling{}
		names := slices.SortedFunc(maps.Keys(attempt), func(a, b string) int {
			return cmp.Compare(s.position[a], s.position[b])
		})
		if len(names) == 0 {
			continue
		}
		size := min(maxHoles, (len(names)+cap(s.idle)-1)/cap(s.idle))
		for part := range slices.Chunk(names, size) {
			some := map[string]filling{}
			for _, name := range part {
				some[name] = attempt[name]
			}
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
				found := s.accepted(worker, part, some)
				lock.Lock()
				defer lock.Unlock()
				maps.Copy(accepted[i], found)
			})
		}
	}
	wait.Wait()
	if failed != nil {
		panic(failed)
	}
	for _, found := range slices.Backward(accepted) {
		maps.Copy(s.filled, found)
	}
}

// accepted are the terms among those for the named holes that antt accepts.
// An error can hide others, so the rest is checked again until antt has no
// complaint.
func (s *search) accepted(worker int, names []string, attempt map[string]filling) map[string]filling {
	attempt = maps.Clone(attempt)
	maps.DeleteFunc(attempt, func(name string, _ filling) bool { return !slices.Contains(names, name) })
	for range maxRounds {
		if len(attempt) == 0 {
			return nil
		}
		if time.Now().After(s.deadline) {
			s.late(attempt)
			return nil
		}
		text, spans := fill(s.outline, s.uses, s.concurrent, attempt)
		text, spans = skip(text, spans, attempt)
		out, done := s.check(worker, text)
		if !done {
			// One of the terms takes too long. Find the others.
			if len(attempt) == 1 {
				s.late(attempt)
				return nil
			}
			names = slices.DeleteFunc(slices.Clone(names), func(name string) bool { _, ok := attempt[name]; return !ok })
			half := len(names) / 2
			found := map[string]filling{}
			maps.Copy(found, s.accepted(worker, names[:half], attempt))
			maps.Copy(found, s.accepted(worker, names[half:], attempt))
			return found
		}
		refused, ok := refusals(out, text, spans)
		if !ok {
			return nil
		}
		if len(refused) == 0 {
			return attempt
		}
		for name, message := range refused {
			f, tried := attempt[name]
			if !tried {
				return nil
			}
			if again, ok := s.learn(name, f, message); ok {
				attempt[name] = again
			} else {
				delete(attempt, name)
			}
		}
	}
	return nil
}

func (s *search) late(attempt map[string]filling) {
	s.lock.Lock()
	defer s.lock.Unlock()
	for name := range attempt {
		if n := s.notes[name]; n != nil {
			n.late = true
		}
	}
}

var (
	unreadEntry = regexp.MustCompile("^`omega` does not read the entry `([^`]*)`")
	limitMet    = regexp.MustCompile(`own limit of|broke off|breaks off|ran out of|gave up|bound of its own`)
	failsAt     = regexp.MustCompile("^`omega`: .* and (?:the goal|the part|it) fails, at ")
	valueOf     = regexp.MustCompile("`(args\\.[^`. ]+)\\.(val|size)` = ([0-9]+)")
)

// learn takes down why antt refuses a term. It returns the term to try
// instead if omega only stumbled over a fact that isn't about numbers.
func (s *search) learn(name string, f filling, message string) (filling, bool) {
	s.lock.Lock()
	defer s.lock.Unlock()
	n := s.notes[name]
	if n == nil {
		return f, false
	}
	if m := unreadEntry.FindStringSubmatch(message); m != nil {
		n.unread[m[1]] = true
		if slices.Contains(f.facts, m[1]) {
			f.facts = slices.DeleteFunc(slices.Clone(f.facts), func(fact string) bool { return fact == m[1] })
			return f, true
		}
	}
	if limitMet.MatchString(message) {
		n.limited = true
	} else if f.closer != "" {
		n.exhausted[f.closer] = true
	}
	if n.values == "" {
		n.values = s.values(message)
	}
	return f, false
}

// values reads from omega's refusal at which parameters the goal fails, by
// the facts that omega has, and writes them as in Go.
func (s *search) values(message string) string {
	at := failsAt.FindStringIndex(message)
	if at == nil || strings.Contains(message, "may be no real counterexample") {
		return ""
	}
	var values []string
	for _, m := range valueOf.FindAllStringSubmatch(message[at[1]:], -1) {
		input, n := s.inputs[m[1]], m[3]
		if input == nil {
			continue
		}
		if m[2] == "size" {
			values = append(values, "len("+input.Name()+") = "+n)
			continue
		}
		basic, ok := input.Type().Underlying().(*types.Basic)
		bits, err := strconv.ParseUint(n, 10, 64)
		if !ok || basic.Info()&types.IsInteger == 0 || err != nil {
			continue
		}
		if basic.Info()&types.IsUnsigned == 0 { // the proof has the bits
			unused := 64 - 8*types.SizesFor("gc", "amd64").Sizeof(basic)
			n = strconv.FormatInt(int64(bits<<unused)>>unused, 10)
		}
		values = append(values, input.Name()+" = "+n)
	}
	return strings.Join(values, ", ")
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
		text, spans := fill(s.outline, s.uses, s.concurrent, s.filled)
		out, done := s.check(0, text)
		refused, ok := refusals(out, text, spans)
		if !done || !ok || len(refused) == 0 {
			return
		}
		for name, message := range refused {
			s.learn(name, s.filled[name], message)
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
					attempt[name] = filling{f.term, slices.Delete(slices.Clone(f.facts), low, high), f.steps, ""}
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

func fill(outline, uses string, concurrent bool, fillings map[string]filling) (string, []span) {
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
	head := importing(out.String(), uses, concurrent) + "\n"
	for i := range spans {
		spans[i].start += len(head)
		spans[i].end += len(head)
	}
	return head + out.String(), spans
}

// complaint matches the class of an error: goals and warnings have none.
var complaint = regexp.MustCompile(`(?m)^(\S+)\.antt:([0-9]+):([0-9]+): [A-Z][A-Za-z]*: `)

// refusals are the holes for which antt refused the candidate's term, with its
// reasons. An error elsewhere leaves open what it thinks of the holes.
func refusals(output, text string, spans []span) (map[string]string, bool) {
	refused := map[string]string{}
	lines := strings.SplitAfter(text, "\n")
	for _, m := range complaint.FindAllStringSubmatchIndex(output, -1) {
		line, _ := strconv.Atoi(output[m[4]:m[5]])
		column, _ := strconv.Atoi(output[m[6]:m[7]])
		if !strings.Contains(output[m[2]:m[3]], "Attempt/") || line < 1 || line > len(lines) {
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
		message := output[m[1]:]
		if end := messageEnd.FindStringIndex(message); end != nil {
			message = message[:end[0]]
		}
		message = strings.Join(strings.Fields(message), " ")
		refused[spans[i].name] = inDeclaration.ReplaceAllString(message, "")
	}
	return refused, true
}

// A message goes on in indented lines. It starts with the declaration.
var (
	messageEnd    = regexp.MustCompile(`\n\S`)
	inDeclaration = regexp.MustCompile("^in `[^`]*`: ")
)

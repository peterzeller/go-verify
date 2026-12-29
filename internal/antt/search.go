package antt

import (
	"go/types"
	"maps"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/peterzeller/go-verify/internal/ir"
)

// A closer is a term that may fill a hole. FACTS stands for what is known at
// the hole, SIZES for the bounds of the slices among the inputs, EQUATIONS for
// what recursive definitions unfold to, and GIVEN for the last premise. The
// kinds are those of the holes that it is for, or none for all.
type closer struct {
	term  string
	kinds string
}

// The first one that antt accepts is written into the proof. Cheap ones and
// those that close most holes come first.
var closers = []closer{
	{"grind only (routine, FACTS)", ""},
	{"omega (words, text_len_is, FACTS)", ""},
	{"grind only (routine, words, smaller_is, EQUATIONS, FACTS)", ""},
	{"omega (wrap, FACTS)", ""},
	{"unfold machine in grind only (routine, FACTS)", "ensures assert requires"},
	{"grind only (keyed, FACTS)", "ensures safe assert requires defined"},
	{"grind only (words, text_len_is, collections, FACTS)", ""},
	{"grind only (words, item_same, item_other, FACTS)", "ensures assert invariant_start invariant_next"},
	{"λ x. grind only (maps, collections, or_comm, FACTS)", "ensures assert"},
	{"grind only (auto, maps, FACTS)", "ensures assert requires"},
	{"grind only (auto, parts, FACTS)", ""},
	{"grind only (auto, products, FACTS)", ""},
	{"grind only (routine, parts, FACTS, SIZES)", ""},
	{"unfold at_index in grind only (routine, parts, FACTS)", "ensures assert requires"},
	{"unfold at_index in simp (placed)", "ensures assert"},
	{"unfold machine without in bits_ext (simp maps)", "ensures assert"},
	{"unfold capacity lit in refl", "ensures assert requires"},
	{"unfold machine in bits_ext (grind only (ap (λ x. x.val) GIVEN))", "ensures assert"},
	{"unfold machine len text_len to_int arrays in grind only (Z.linear, FACTS)", ""},
	{"unfold machine len text_len to_int arrays in grind_qf only (FACTS)", ""},
	{"unfold machine len text_len arrays in cc (FACTS)", "ensures assert"},
	{"unfold arrays in grind only (routine, FACTS)", ""},
	{"unfold constants in grind only (lookup, FACTS)", "ensures assert requires"},
	{"λ x. unfold literals in grind only (collections, or_comm)", "ensures assert"},
	{"λ x. omega collections", "ensures assert"},
	{"grind only (equal_words, wrap, FACTS)", "ensures assert requires"},
	{"unfold literals in grind only (written, Z.linear)", "defined safe assert requires"},
	{"unfold literals in grind only (auto, maps, written, collections, FACTS)", "ensures assert requires"},
	{"grind (routine)", ""},
}

// These only compute, so they fail at once. The others can take long to give
// up on a claim about constants.
var computing = []closer{
	{"unfold constants in refl", ""},
	{"unfold literals in simp written", ""},
}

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
// that it gives a run. No run starts after the deadline. Nothing trusts the
// search: a proof that it finds is checked like a saved one. It returns the
// best candidate and the holes that are left. A quick search keeps facts that
// the proof doesn't need.
func Search(p *ir.Program, key string, deadline time.Time, quick bool, check func(proof string) (string, bool)) (string, []Hole) {
	outline, holes, defs := outlined(p)
	var sizes []string
	for i := range p.Signature.Params().Len() {
		if _, ok := p.Signature.Params().At(i).Type().Underlying().(*types.Slice); ok {
			name := "args." + inputName(p.Contract, i)
			sizes = append(sizes, "sizes "+name, "nil_empty "+name)
		}
	}
	s := &search{outline: outline, key: key, uses: defs.generated(key), check: check, deadline: deadline, filled: map[string]filling{}}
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
			facts, term := h.Facts, strings.NewReplacer("GIVEN", last, "EQUATIONS", strings.Join(defs.equations, ", ")).Replace(c.term)
			if strings.Contains(term, "SIZES") {
				facts, term = slices.Concat(facts, sizes), strings.ReplaceAll(term, ", SIZES", "")
			}
			attempt[h.Name] = filling{term, facts}
		}
		return attempt
	}
	all := func(string) bool { return true }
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
	rest := map[string]filling{}
	for name, f := range found {
		if _, ok := s.filled[name]; !ok { // it needs what the calls share
			rest[name] = f
		}
	}
	s.try(rest)
	for _, c := range closers[1:] {
		if !c.call() {
			s.try(attempts(c, all))
		}
	}
	if !quick && len(s.filled) == len(holes) {
		s.shorten()
	}
	s.try(nil)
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
}

func (f filling) String() string {
	facts := strings.Join(f.facts, ", ")
	if facts == "" {
		return strings.NewReplacer(", FACTS", "", "FACTS", "()").Replace(f.term)
	}
	return strings.ReplaceAll(f.term, "FACTS", facts)
}

type search struct {
	outline, key, uses string
	check              func(string) (string, bool)
	deadline           time.Time
	filled             map[string]filling
}

// try keeps the terms of the attempt that antt accepts. An error can hide
// others, so the rest is checked again until antt has no complaint.
func (s *search) try(attempt map[string]filling) {
	if attempt != nil && len(attempt) == 0 {
		return
	}
	for range maxRounds {
		if time.Now().After(s.deadline) {
			return
		}
		all := maps.Clone(s.filled)
		maps.Copy(all, attempt)
		text, spans := fill(s.outline, s.uses, all)
		out, done := s.check(text)
		if !done {
			// One of the terms takes too long. Find the others.
			if len(attempt) > 1 {
				names := slices.Sorted(maps.Keys(attempt))
				for half := range slices.Chunk(names, (len(names)+1)/2) {
					part := map[string]filling{}
					for _, name := range half {
						part[name] = attempt[name]
					}
					s.try(part)
				}
			}
			return
		}
		refused, ok := refusals(out, s.key, text, spans)
		if !ok {
			return
		}
		if len(refused) == 0 {
			s.filled = all
			return
		}
		for name := range refused {
			if _, tried := attempt[name]; !tried {
				delete(s.filled, name)
			}
			delete(attempt, name)
		}
		if attempt != nil && len(attempt) == 0 {
			return
		}
	}
}

const maxRounds = 30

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
					attempt[name] = filling{f.term, slices.Delete(slices.Clone(f.facts), low, high)}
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
func refusals(output, key, text string, spans []span) (map[string]bool, bool) {
	refused := map[string]bool{}
	lines := strings.SplitAfter(text, "\n")
	for _, m := range complaint.FindAllStringSubmatch(output, -1) {
		line, _ := strconv.Atoi(m[2])
		column, _ := strconv.Atoi(m[3])
		if !strings.HasSuffix(m[1], "/Proof/"+key) || line < 1 || line > len(lines) {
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

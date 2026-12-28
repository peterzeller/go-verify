package antt

import (
	"go/types"
	"maps"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/ir"
)

// A closer is a term that may fill a hole. FACTS stands for what is known at
// the hole, SIZES for the bounds of the slices among the inputs, and GIVEN for the last premise. The kinds are those of the holes that it is for, or none for all.
type closer struct {
	term  string
	kinds string
}

// The first one that antt accepts is written into the proof. Cheap ones and
// those that close most holes come first.
var closers = []closer{
	{"grind only (routine, FACTS)", ""},
	{"omega (words, text_len_is, FACTS)", ""},
	{"unfold machine in grind only (routine, FACTS)", "ensures assert requires"},
	{"grind only (keyed, FACTS)", "ensures safe assert requires defined"},
	{"grind only (words, text_len_is, collections, FACTS)", ""},
	{"λ x. grind only (maps, collections, or_comm, FACTS)", "ensures assert"},
	{"grind only (auto, maps, FACTS)", "ensures assert requires"},
	{"grind only (auto, parts, FACTS)", ""},
	{"grind only (routine, parts, FACTS, SIZES)", ""},
	{"unfold at_index in grind only (routine, parts, FACTS, SIZES)", "ensures assert"},
	{"unfold at_index in simp (placed)", "ensures assert"},
	{"unfold machine without in bits_ext (simp maps)", "ensures assert"},
	{"unfold machine in bits_ext (grind only (ap (λ x. x.val) GIVEN))", "ensures assert"},
	{"unfold machine len text_len to_int arrays in grind only (Z.linear, FACTS)", ""},
	{"unfold machine len text_len to_int arrays in grind_qf only (FACTS)", ""},
	{"unfold machine len text_len arrays in cc (FACTS)", "ensures assert"},
	{"unfold arrays in grind only (routine, FACTS)", ""},
	{"grind (routine)", ""},
}

// Search looks for a proof: it starts with the outline and tries the closers
// on its holes. The function check runs antt on a candidate, where holes are
// allowed, and returns its output. Nothing trusts the search: a proof that it
// finds is checked like a saved one. It returns the best candidate and the
// holes that are left.
func Search(p *ir.Program, key string, check func(proof string) string) (string, []Hole) {
	outline, holes := outlined(p)
	var sizes []string
	for i := range p.Signature.Params().Len() {
		if _, ok := p.Signature.Params().At(i).Type().Underlying().(*types.Slice); ok {
			name := "args." + inputName(p.Contract, i)
			sizes = append(sizes, "sizes "+name, "nil_empty "+name)
		}
	}
	s := &search{outline: outline, key: key, check: check, filled: map[string]filling{}}
	for _, c := range closers {
		attempt := map[string]filling{}
		for _, h := range holes {
			if _, ok := s.filled[h.Name]; ok || c.kinds != "" && !slices.Contains(strings.Fields(c.kinds), h.Kind) {
				continue
			}
			last := h.Facts[len(h.Facts)-1]
			if strings.Contains(c.term, "GIVEN") && !strings.HasPrefix(last, "given") {
				continue
			}
			facts, term := h.Facts, strings.ReplaceAll(c.term, "GIVEN", last)
			if strings.Contains(term, "SIZES") {
				facts, term = slices.Concat(facts, sizes), strings.ReplaceAll(term, ", SIZES", "")
			}
			attempt[h.Name] = filling{term, facts}
		}
		s.try(attempt)
	}
	s.shorten()
	s.try(nil)
	proof, _ := fill(outline, key, s.filled)
	return proof, slices.DeleteFunc(slices.Clone(holes), func(h Hole) bool { _, ok := s.filled[h.Name]; return ok })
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
	outline, key string
	check        func(string) string
	filled       map[string]filling
}

// try keeps the terms of the attempt that antt accepts. An error can hide
// others, so the rest is checked again until antt has no complaint.
func (s *search) try(attempt map[string]filling) {
	if attempt != nil && len(attempt) == 0 {
		return
	}
	for range maxRounds {
		all := maps.Clone(s.filled)
		maps.Copy(all, attempt)
		text, spans := fill(s.outline, s.key, all)
		refused, ok := refusals(s.check(text), s.key, text, spans)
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
// time that the proof takes from now on.
func (s *search) shorten() {
	most := 0
	for _, f := range s.filled {
		most = max(most, len(f.facts))
	}
	for i := most - 1; i >= 0; i-- {
		attempt := map[string]filling{}
		for name, f := range s.filled {
			if i < len(f.facts) && strings.Contains(f.term, "FACTS") {
				attempt[name] = filling{f.term, slices.Delete(slices.Clone(f.facts), i, i+1)}
			}
		}
		s.try(attempt)
	}
}

var holeName = regexp.MustCompile(`\?[a-z_]+[0-9]*`)

// span is the text in a candidate that fills a hole.
type span struct {
	name       string
	start, end int
}

func fill(outline, key string, fillings map[string]filling) (string, []span) {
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
	head := importing(out.String(), key) + "\n"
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

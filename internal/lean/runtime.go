package lean

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/ir"
)

func observation(x ir.Observation) term {
	if x.Reg != 0 {
		return app(".reg", nat(x.Reg))
	}
	n := strconv.FormatInt(x.Num, 10)
	if x.Num < 0 {
		n = "(" + n + ")"
	}
	return app(".num", atom(n))
}

func condition(f ir.Fact) (term, error) {
	x, y := observation(f.X), observation(f.Y)
	switch f.Test {
	case ir.Less:
		return app(".lt", x, y), nil
	case ir.AtMost:
		return app(".le", x, y), nil
	case ir.Equal:
		return app(".eq", x, y), nil
	case ir.Different:
		return app(".ne", x, y), nil
	case ir.Receive:
		return app(".fromSlot", nat(f.Key), x), nil
	case ir.Countdown:
		return app(".countdown", x, y), nil
	case ir.LastIndex:
		return app(".lastIndex", x, y), nil
	case ir.DepthBelow:
		return app(".depthBelow", nat(f.Key)), nil
	default:
		return term{}, fmt.Errorf("unknown runtime condition %d", f.Test)
	}
}

func effect(s ir.Site) (term, error) {
	x, y, z := observation(s.X), observation(s.Y), observation(s.Z)
	switch s.Effect {
	case ir.Dereference:
		return app(".observe", app(".deref", x)), nil
	case ir.Invoke:
		return app(".observe", app(".invoke", x)), nil
	case ir.MapStore:
		return app(".observe", app(".mapStore", x)), nil
	case ir.Hashable:
		return app(".observe", app(".comparable", x)), nil
	case ir.Assert:
		return app(".observe", app(".assertion", x)), nil
	case ir.Index:
		return app(".observe", app(".index", x, y)), nil
	case ir.SliceView:
		return app(".observe", app(".slice", x, y, z)), nil
	case ir.Make:
		return app(".observe", app(".make", x, y, nat(s.Key))), nil
	case ir.Extend:
		return app(".observe", app(".extend", x, y, nat(s.Key))), nil
	case ir.Divide:
		return app(".observe", app(".divide", x)), nil
	case ir.Shift:
		return app(".observe", app(".shift", x)), nil
	case ir.CanIncrement:
		return app(".observe", app(".canIncrement", x)), nil
	case ir.Panic:
		return app(".observe", atom(".panic")), nil
	case ir.Require:
		var rel string
		switch ir.Relation(s.Key) {
		case ir.AtMost:
			rel = ".le"
		case ir.Less:
			rel = ".lt"
		case ir.Equal:
			rel = ".eq"
		case ir.Different:
			rel = ".ne"
		default:
			return term{}, fmt.Errorf("unknown library requirement %d", s.Key)
		}
		return app(".observe", app(".require", app(rel, x, y))), nil
	case ir.Publish:
		return app(".publish", nat(s.Key), x), nil
	case ir.Foreign:
		return app(".foreign", nat(s.Key)), nil
	case ir.Activate:
		return app(".call", nat(s.Key)), nil
	case ir.Nest:
		return app(".nest", nat(s.Key)), nil
	case ir.RangeStep:
		return app(".again", atom(".finite")), nil
	case ir.ExternalStep:
		return app(".again", app(".external", nat(s.Key))), nil
	case ir.Increment:
		return app(".again", app(".increment", x)), nil
	case ir.Decrease:
		return app(".again", app(".decrease", x, y)), nil
	case ir.Decrement:
		return app(".again", atom(".decrement")), nil
	case ir.Halve:
		return app(".again", atom(".halve")), nil
	case ir.NoProgress:
		return app(".again", atom(".unchecked")), nil
	default:
		return term{}, fmt.Errorf("unknown runtime effect %d", s.Effect)
	}
}

func runtimeSite(b *strings.Builder, s ir.Site) error {
	fmt.Fprintf(b, "  ⟨%d, [", s.Node)
	for i, g := range s.Guards {
		c, err := condition(g)
		if err != nil {
			return err
		}
		if i != 0 {
			b.WriteString(", ")
		}
		c.write(b, 2)
	}
	b.WriteString("], ")
	a, err := effect(s)
	if err != nil {
		return err
	}
	a.write(b, 2)
	b.WriteString("⟩")
	return nil
}

// Runtime emits data only. No user-controlled spelling, path, comment or
// identifier is interpolated into the module. Split the main theorem into
// small kernel reductions so the cost is linear in the number of sites.
func Runtime(sites []ir.Site) (string, error) {
	var b strings.Builder
	b.WriteString("import Runtime\nopen GV GV.Runtime\nset_option maxHeartbeats 10000000\nset_option maxRecDepth 20000\n")
	b.WriteString("def empty : Code := []\ntheorem start : Certified empty := certified rfl\n")
	code, proof := atom("empty"), atom("start")
	batch := 0
	for chunk := range slices.Chunk(sites, 64) {
		name := "batch" + strconv.Itoa(batch)
		fmt.Fprintf(&b, "def %s : Code := [\n", name)
		for i, s := range chunk {
			if i != 0 {
				b.WriteString(",\n")
			}
			if err := runtimeSite(&b, s); err != nil {
				return "", err
			}
		}
		fmt.Fprintf(&b, "\n]\ntheorem %s_ok : Certified %s := certified (by decide)\n", name, name)
		code = app("List.append", atom(name), code)
		proof = app("GV.Runtime.append", atom(name+"_ok"), proof)
		batch++
	}
	b.WriteString("def project : Code := ")
	code.write(&b, 0)
	b.WriteString("\nnoncomputable def program := GV.Runtime.program project\ntheorem verified : GV.TotalCorrect program := GV.Runtime.sound ")
	proof.write(&b, 0)
	b.WriteByte('\n')
	return b.String(), nil
}

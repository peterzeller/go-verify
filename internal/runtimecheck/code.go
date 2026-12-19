package runtimecheck

import (
	"slices"

	"github.com/peterzeller/go-verify/internal/ir"
)

// Each choice in the Lean semantics has its own arbitrary valuation. Give
// the registers at a site consecutive numbers in order of first use. Equal
// registers must still be equal. Flow slots and node IDs have project-wide
// meaning, so they are never renamed here.
type registers map[uint]uint

func (m registers) local(x ir.Observation) ir.Observation {
	if x.Reg == 0 {
		return x
	}
	id := m[x.Reg]
	if id == 0 {
		id = uint(len(m)) + 1
		m[x.Reg] = id
	}
	return ir.Observation{Reg: id}
}

type prefix struct {
	parent uint
	fact   ir.Fact
}

type point struct {
	node, key, guards uint
	effect            ir.Effect
	x, y, z           ir.Observation
}

// Code returns the distinct observations for kernel checking. Both
// Enabled and imports use list membership, independent of order or
// multiplicity. Intern the exact paths, without a probabilistic hash.
// Keep the full source report intact for diagnostics.
func (r Report) Code() []ir.Site {
	paths := map[prefix]uint{}
	seen := map[point]bool{}
	var out []ir.Site
	for _, s := range r.Sites {
		names := registers{}
		s.X = names.local(s.X)
		s.Y = names.local(s.Y)
		s.Z = names.local(s.Z)
		guards := slices.Clone(s.Guards)
		var path uint
		for i, g := range guards {
			g.X = names.local(g.X)
			g.Y = names.local(g.Y)
			guards[i] = g
			step := prefix{path, g}
			if paths[step] == 0 {
				paths[step] = uint(len(paths)) + 1
			}
			path = paths[step]
		}
		id := point{s.Node, s.Key, path, s.Effect, s.X, s.Y, s.Z}
		if seen[id] {
			continue
		}
		seen[id] = true
		s.Guards = guards
		out = append(out, s)
	}
	return out
}

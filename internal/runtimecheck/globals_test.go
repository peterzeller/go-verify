package runtimecheck

import "testing"

func TestFrozenGlobals(t *testing.T) {
	const decls = `
import "slices"
type cfg struct{ n int; p *int }
var count int
var names = map[string]int{"a": 1}
var table = []int{3, 1, 2}
var conf = &cfg{n: 1, p: new(int)}
var _ = slices.Sort[[]int] // keep the import used in every case
`
	// Initializers may write; everyone else reads.
	solved(t, program(t, decls+`
func init(){ count = 2; if names != nil { names["b"] = 2 }; table = append(table, 4); slices.Sort(table); conf = &cfg{n: 3} }
func main(){ _ = count + names["a"] + len(table); if conf != nil { _ = conf.n } }`))
	for _, tc := range []struct{ name, body, reason string }{
		{"assign", "func main(){ count = 1 }", "store writes global example.org/project.count, which is frozen after initialization"},
		{"map", `func main(){ names["c"] = 3 }`, "map update writes global example.org/project.names"},
		{"element", "func main(){ table[0] = 1 }", "writes global example.org/project.table"},
		{"field", "func main(){ conf.n = 2 }", "writes global example.org/project.conf"},
		{"library", "func main(){ slices.Sort(table) }", "slices.Sort writes global example.org/project.table"},
		{"helper of init", "func set(){ count = 1 }\nfunc init(){ set() }\nfunc main(){}", "writes global example.org/project.count"},
		{"closure in init", "var later func()\nfunc init(){ later = func(){ count = 1 } }\nfunc main(){ later() }", "writes global example.org/project.count"},
	} {
		t.Run(tc.name, func(t *testing.T) { rejected(t, program(t, decls+tc.body), tc.reason) })
	}
}

func TestTrustedGlobals(t *testing.T) {
	const spec = "package main\n\nunchecked func bump() {\n}\n"
	const body = `
var hidden int
func bump(){ hidden++ }
`
	// State only a trusted body uses stays private to it.
	solved(t, programWith(t, spec, body+"func main(){ bump() }"))
	rejected(t, programWith(t, spec, body+"func main(){ bump(); _ = hidden }"), "trusted body example.org/project.bump writes global hidden, which checked code uses")
}

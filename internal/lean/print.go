// Package lean serializes a typed verifier program as Lean source.
// Only constructor names from this file and typed literals enter terms.
// The actual Lean parser, elaborator and kernel check the result at check time.
package lean

import (
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
)

// term is a layout tree. Compute flat widths once, then wrap at argument
// boundaries without tokenizing or editing rendered Lean.
type term struct {
	head  string
	args  []term
	width int
}

func atom(s string) term              { return term{head: s, width: len(s)} }
func nat[T ~uint | ~uint32](x T) term { return atom(strconv.FormatUint(uint64(x), 10)) }

func app(head string, args ...term) term {
	t := term{head: head, args: args, width: len(head) + 2}
	for _, a := range args {
		t.width += 1 + a.width
	}
	return t
}

func (t term) write(b *strings.Builder, indent int) {
	guard.Depth()
	if len(t.args) == 0 {
		b.WriteString(t.head)
		return
	}
	b.WriteByte('(')
	b.WriteString(t.head)
	col := indent + len(t.head) + 1
	for _, a := range t.args {
		if col+a.width+2 > 100 {
			col = min(indent+2, 40)
			b.WriteByte('\n')
			if col > 0 {
				b.WriteString(strings.Repeat(" ", col))
			}
		} else {
			col++
			b.WriteByte(' ')
		}
		a.write(b, col)
		col += a.width
	}
	b.WriteByte(')')
}

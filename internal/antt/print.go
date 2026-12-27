// Package antt serializes a typed verifier program as source for the antt
// proof assistant. It is a prototype of a second backend next to package
// lean: both print the same internal/ir tree. It covers a part of the
// language and rejects everything else, so a printed program never drops a
// part of the Go function.
package antt

import (
	"fmt"
	"math"
	"strings"
	"unicode/utf8"

	"github.com/peterzeller/go-verify/internal/guard"
)

// term is a layout tree, as in package lean. A binder prints `λ x. body`.
type term struct {
	head  string
	args  []term
	width int
}

func atom(s string) term { return term{head: s, width: utf8.RuneCountInString(s)} }

func app(head string, args ...term) term {
	t := term{head: head, args: args, width: utf8.RuneCountInString(head) + 2}
	for _, a := range args {
		t.width += 1 + a.width
	}
	return t
}

func lambda(names string, body term) term { return app("λ "+names+".", body) }

// Lines break at arguments. The layout rule of antt ends a declaration only
// at its own column, so any deeper indentation continues it.
func (t term) write(b *strings.Builder, indent int) { t.print(b, indent, 100) }

func (t term) print(b *strings.Builder, indent, limit int) {
	guard.Depth()
	if len(t.args) == 0 {
		b.WriteString(t.head)
		return
	}
	b.WriteString("(" + t.head)
	if indent+t.width <= limit {
		for _, a := range t.args {
			b.WriteByte(' ')
			a.print(b, indent, limit)
		}
	} else {
		inner := min(indent+2, 60)
		for _, a := range t.args {
			b.WriteString("\n" + strings.Repeat(" ", inner))
			a.print(b, inner, limit)
		}
	}
	b.WriteByte(')')
}

// flat prints a term on one line.
func flat(t term) string {
	var b strings.Builder
	t.print(&b, 0, math.MaxInt)
	return b.String()
}

func unsupported(format string, args ...any) {
	guard.Reject("not yet supported by the antt backend: %s", fmt.Sprintf(format, args...))
}

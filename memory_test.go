package main

import (
	"path/filepath"
	"testing"
)

// A loop writes all of a slice. The invariant states what it has written.
func TestLoopWrites(t *testing.T) {
	needsAntt(t)
	src := func(body string) *source {
		return load(pointerFixture(t, "func F(xs []int, v int) { for i := 0; i < len(xs); i++ { "+body+" } }", `func F(xs []int, v int) {
    borrows write(xs)
    ensures forall x in xs { x == v }

    loop 1 {
        invariant 0 <= i && i <= len(xs)
        invariant forall x in xs[:i] { x == v }
        decreases integer(len(xs)) - i
    }
}`), "")
	}
	proof := proveSaved(t, src("xs[i] = v"), "F")
	refuse(t, src("xs[0] = v"), "F", proof)
}

// Calls to a function that writes one position. The caller keeps what the
// first call wrote because the second call's region excludes it.
func TestCallWrites(t *testing.T) {
	needsAntt(t)
	proveClaim(t, `func set(xs []int, i, v int) { xs[i] = v }
func F(xs []int, v int) { set(xs, 0, v); set(xs, 1, v) }`, `func set(xs []int, i, v int) {
    requires 0 <= i && i < len(xs)
    borrows write(xs[i:i+1])
    ensures xs[i] == v
}

func F(xs []int, v int) {
    requires len(xs) >= 2
    borrows write(xs)
    ensures xs[0] == v && xs[1] == v
}`, "write(xs[i:i+1])", "write(xs)")
}

// Drain reads the fields of an object after calls that write it and calls
// that write nothing. The branch on kind decides whether a scan progressed,
// and the loop has no exit besides the break.
const drainGo = `package stream
import (
	"go/scanner"
	"go/token"
)
func Drain(s *scanner.Scanner) int {
	n := 0
	for {
		_, kind, _ := s.Scan()
		if kind == token.EOF {
			break
		}
		n = len(kind.String())
	}
	return n
}
`
const drainSpec = `package stream
import "go/scanner"
import "go/token"
opaque scanner.Scanner { Remaining int }
extern func (s *scanner.Scanner) Scan() (pos token.Pos, kind token.Token, text string) {
	borrows write(s)
	requires s != nil && s.Remaining >= 0
	ensures s != nil && s.Remaining >= 0
	ensures kind != token.EOF implies s.Remaining < old(s.Remaining)
}
extern func (t token.Token) String() string {}
func Drain(s *scanner.Scanner) int {
	borrows write(s)
	requires s != nil && s.Remaining >= 0
	ensures s.Remaining >= 0
	loop 1 {
		invariant s != nil && s.Remaining >= 0
		decreases s.Remaining
	}
}
`

// TestFieldsAcrossCalls checks Drain. A scan that may leave Remaining as it is
// doesn't end the loop.
func TestFieldsAcrossCalls(t *testing.T) {
	needsAntt(t)
	dir := t.TempDir()
	write(filepath.Join(dir, "stream.go"), drainGo)
	spec := filepath.Join(dir, "stream.goverify")
	write(spec, drainSpec)
	proof := proveSaved(t, load(dir, ""), "Drain")
	edit(t, spec, "s.Remaining < old(s.Remaining)", "s.Remaining <= old(s.Remaining)")
	refuse(t, load(dir, ""), "Drain", proof)
}

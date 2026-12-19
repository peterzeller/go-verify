package main

import (
	"go/scanner"
	"go/token"
)

// Each non-EOF scan consumes at least one source byte, except for a
// possible final inserted semicolon. Reserve one more slot for EOF.
const maxSpecBytes = 1<<24 - 2

func scanSpec(path string, data []byte) parser {
	if len(data) > maxSpecBytes {
		fail(invalid, token.Position{}, "contract %s exceeds the %d byte limit", path, maxSpecBytes)
	}
	var sc scanner.Scanner
	f := token.NewFileSet().AddFile(path, -1, len(data))
	// Init can report a bad first character before Scan is ever called.
	// The callback always returns, even when the file has several errors.
	var first *scanner.Error
	sc.Init(f, data, func(pos token.Position, msg string) {
		if first == nil {
			first = &scanner.Error{Pos: pos, Msg: msg}
		}
	}, 0)
	p := scanTokens(&sc, f)
	if first != nil {
		fail(invalid, first.Pos, "%s", first.Msg)
	}
	return p
}

// scanTokens consumes an initialized scanner through the final EOF.
// Retain explicit semicolons and skip only the ones inserted by Go.
func scanTokens(sc *scanner.Scanner, f *token.File) parser {
	var p parser
	for {
		pos, t, s := sc.Scan()
		if t == token.SEMICOLON && s == "\n" {
			continue
		}
		if t != token.EOF && s == "" {
			s = t.String()
		}
		p.toks = appendToken(p.toks, lexeme{t, s, f.PositionFor(pos, false)})
		if t == token.EOF {
			break
		}
	}
	return p
}

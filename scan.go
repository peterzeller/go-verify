package main

import (
	"go/scanner"
	"go/token"
)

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

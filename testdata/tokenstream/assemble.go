package main

// assemble isolates the parser's buffer updates from scanner I/O.
// The integration test supplies parser, lexeme and appendToken.
func assemble(tokens []lexeme, eof lexeme) []lexeme {
	var p parser
	for _, tok := range tokens {
		p.toks = appendToken(p.toks, tok)
	}
	p.toks = appendToken(p.toks, eof)
	return p.toks
}

package main

import (
	"go/token"
	"strconv"
	"strings"
)

// '@' cannot occur in a Go identifier or import path. Keep the Go object
// identity separate from the proof target, including for receiver methods.
func specKey(function, spec string) string {
	if spec == "" {
		return function
	}
	return function + "@" + spec
}

func functionName(key string) string {
	name, _, _ := strings.Cut(key, "@")
	return name
}

func functionFlags(key string) []string {
	name, spec, named := strings.Cut(key, "@")
	args := []string{"--func", name}
	if named {
		args = append(args, "--spec", spec)
	}
	return args
}

func (p *parser) use(d *declaration) {
	var helper string
	if p.cur().tok == token.STRING {
		path := p.pop()
		importPath, err := strconv.Unquote(path.text)
		if err != nil {
			fail(invalid, path.pos, "invalid import path in uses")
		}
		p.want(".")
		helper = "linked " + importPath + "." + p.name().text
		p.want(".")
	} else {
		helper = p.name().text
		p.want(".")
	}
	spec := p.name()
	for p.eat(".") {
		helper += "." + spec.text
		spec = p.name()
	}
	if d.uses == nil {
		d.uses = make(map[string]lexeme)
	}
	if _, found := d.uses[helper]; found {
		fail(invalid, spec.pos, "duplicate uses for %s", helper)
	}
	d.uses[helper] = spec
}

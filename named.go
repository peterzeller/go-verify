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

// initNumber reads the number in the name of an init function, such as init.2 or
// init.cache.2. The scanner sees .2 as one token.
func (p *parser) initNumber() string {
	num := p.cur()
	if n, err := strconv.Atoi(strings.TrimPrefix(num.text, ".")); num.tok != token.FLOAT || num.text[0] != '.' || err != nil || n < 1 {
		return ""
	}
	p.pop()
	return num.text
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
	} else {
		helper = p.name().text + p.initNumber()
	}
	p.want(".")
	spec := p.name()
	for {
		number := p.initNumber()
		if number == "" && p.cur().text != "." {
			break
		}
		helper += "." + spec.text + number
		p.want(".")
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

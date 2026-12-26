package main

import (
	"errors"
	"go/token"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
)

// Lean files under proofs/Lemmas at the module root belong to the user. A
// saved proof uses `import Lemmas.Count` for proofs/Lemmas/Count.lean. They
// can import each other and the generated modules of any package.

const lemmaPrefix = "Lemmas."

// A leanModule is a source file that a proof imports. Path is empty if this
// process generated the text.
type leanModule struct{ name, path, text string }

// supports lists the modules that a proof needs besides the core library, the
// program and its definitions, each after the ones it imports.
func (p *proofInput) supports(root string) []leanModule {
	known := map[string]bool{"Generated": true, "Generated." + p.a.key: true}
	for _, m := range p.a.definitions() {
		known[m.name] = true
	}
	var out []leanModule
	open := map[string]bool{}
	var visit func(from, text string)
	visit = func(from, text string) {
		guard.Depth()
		for _, name := range leanImports(text) {
			if open[name] {
				fail(unproved, token.Position{}, "%s: import cycle through %s", from, name)
			}
			if known[name] {
				continue
			}
			var path, missing string
			switch {
			case strings.HasPrefix(name, lemmaPrefix):
				path, missing = lemmaPath(root, name), "no such file"
			case strings.HasPrefix(name, "Generated."):
				// This is only context for the lemmas. The program and its
				// definitions never come from disk.
				path, missing = modulePath(filepath.Join(root, ".goverify", "lean"), name, ".lean"), "run go-verify generate for its package"
			default:
				continue
			}
			known[name] = true
			data, err := os.ReadFile(path)
			if errors.Is(err, os.ErrNotExist) {
				fail(unproved, token.Position{}, "%s: import %s: %s: %s", from, name, path, missing)
			}
			must(err)
			open[name] = true
			visit(path, string(data))
			delete(open, name)
			out = append(out, leanModule{name, path, string(data)})
		}
	}
	visit(p.proof, p.user)
	return out
}

// lemmaLibraryHint helps with a Lake configuration from before proofs/Lemmas
// was supported. The commands don't use it, but the editor does.
func lemmaLibraryHint(root string) string {
	if _, err := os.Stat(filepath.Join(root, "proofs", "Lemmas")); err != nil {
		return ""
	}
	path := filepath.Join(root, "lakefile.toml")
	config, err := os.ReadFile(path)
	if err != nil || strings.Contains(string(config), `"Lemmas"`) {
		return ""
	}
	i := strings.Index(editorConfig, "# Your own lemmas")
	return "To open proofs that import Lemmas in the editor, add this to " + path + ":\n\n" + editorConfig[max(i, 0):] + "\n"
}

func lemmaPath(root, name string) string {
	return modulePath(filepath.Join(root, "proofs"), name, ".lean")
}

// leanImports reads the header of a Lean file. A name in quotes, as in
// Lemmas.«my file», loses them.
func leanImports(src string) []string {
	var out []string
	importing := false
	for {
		src = skipLeanSpace(src)
		end := 0
		for quoted := false; end < len(src); {
			if rest := src[end:]; strings.HasPrefix(rest, "«") || strings.HasPrefix(rest, "»") {
				quoted = strings.HasPrefix(rest, "«")
				end += len("«")
				continue
			}
			if !quoted && strings.ContainsRune(" \t\r\n", rune(src[end])) {
				break
			}
			end++
		}
		word := src[:end]
		src = src[end:]
		switch {
		case importing && word == "all":
		case importing:
			out = append(out, strings.NewReplacer("«", "", "»", "").Replace(word))
			importing = false
		case word == "import":
			importing = true
		case !slices.Contains([]string{"module", "prelude", "public", "private", "meta", "runtime"}, word):
			return out
		}
		if word == "" {
			return out
		}
	}
}

// skipLeanSpace drops spaces and comments, which can be nested.
func skipLeanSpace(src string) string {
	depth := 0
	for src != "" {
		switch {
		case strings.HasPrefix(src, "/-"):
			depth++
			src = src[2:]
		case depth > 0 && strings.HasPrefix(src, "-/"):
			depth--
			src = src[2:]
		case depth > 0 || strings.ContainsRune(" \t\r\n", rune(src[0])):
			src = src[1:]
		case strings.HasPrefix(src, "--"):
			_, src, _ = strings.Cut(src, "\n")
		default:
			return src
		}
	}
	return src
}

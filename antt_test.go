package main

import (
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// needsAntt skips a test without a built antt checkout. Tests share one antt
// cache, so that only the first check starts cold.
func needsAntt(t *testing.T) {
	t.Helper()
	if testing.Short() || os.Getenv("ANTT_HOME") == "" {
		t.Skip("needs ANTT_HOME, a built antt checkout")
	}
	if os.Getenv("ANTT_CACHE_DIR") == "" {
		t.Setenv("ANTT_CACHE_DIR", t.TempDir())
	}
	t.Setenv("GOVERIFY_CACHE", t.TempDir())
}

// anttAlone checks a saved antt proof, but not the functions that it calls.
func anttAlone(t *testing.T, dir, name string) diagnostic {
	t.Helper()
	c := &checker{src: load(dir, ""), visiting: map[string]bool{}, checked: map[string]*proved{}}
	defer c.closeAntt()
	return diagnose(func() {
		c.verifyInput(c.prepare(name))
	})
}

func isAntt(path string) bool { return filepath.Ext(path) == ".antt" }

// Every saved antt proof of the repository holds.
func TestAnttProofs(t *testing.T) {
	needsAntt(t)
	var files []string
	for _, pattern := range []string{"proofs/*", "examples/*/proofs/*", "examples/packages/*/proofs/*"} {
		found, err := filepath.Glob(pattern)
		if err != nil {
			t.Fatal(err)
		}
		for _, file := range found {
			if isAntt(file) {
				files = append(files, file)
			}
		}
	}
	if len(files) < 248 {
		t.Fatalf("lost antt proofs: %v", files)
	}
	for _, file := range files {
		t.Run(file, func(t *testing.T) {
			name := strings.TrimSuffix(filepath.Base(file), ".antt")
			if d := anttAlone(t, filepath.Dir(filepath.Dir(file)), name); d.status != verified {
				t.Fatalf("%s: %s", statusName(d.status), d.text)
			}
		})
	}
}

// moduleCopy has what the root package needs to be loaded and checked.
func moduleCopy(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	err := filepath.WalkDir(".", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			switch path {
			case ".git", ".github", ".agents", ".goverify", "docs", "examples", "specs", "testdata":
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(path, "_test.go") && d.Type().IsRegular() && path != "go-verify" {
			write(filepath.Join(root, path), contents(t, path))
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	return root
}

// anttFixture also has the lemmas that proofs of several packages use.
func anttFixture(t *testing.T, name string) string {
	t.Helper()
	dir := fixture(t, name)
	for _, lemma := range []string{"Cursor.antt", "Minimum.antt", "Recursion.antt"} {
		path := filepath.Join("proofs", "Lemmas", lemma)
		write(filepath.Join(moduleRoot(dir), path), contents(t, path))
	}
	return dir
}

// unproven has the packages of the main project without their saved proofs.
func unproven(t *testing.T) string {
	t.Helper()
	root := moduleCopy(t)
	err := filepath.WalkDir("examples", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() && (d.Name() == "proofs" || d.Name() == ".goverify") {
			return filepath.SkipDir
		}
		if d.Type().IsRegular() {
			write(filepath.Join(root, path), contents(t, path))
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	saved, err := filepath.Glob(filepath.Join(root, "proofs", "*.antt"))
	if err != nil {
		t.Fatal(err)
	}
	for _, path := range saved {
		if err := os.Remove(path); err != nil {
			t.Fatal(err)
		}
	}
	return root
}

// A new proof has the routine steps filled in. antt must accept them for each
// contract that the backend prints, and must not take the holes for a proof.
func TestAnttOutlines(t *testing.T) {
	needsAntt(t)
	root := unproven(t)
	// The examples have no function with one loop after another.
	write(filepath.Join(root, "examples", "loops", "loops.go"), sequentialLoops)
	write(filepath.Join(root, "examples", "loops", "loops.goverify"), sequentialContracts)
	write(filepath.Join(root, "examples", "names", "names.go"), clashingNames)
	write(filepath.Join(root, "examples", "names", "names.goverify"), clashingContracts)
	projectOutput(t, verified, "generate", root+"/...")
	p := editorProject(root)
	p.tool = anttTool(anttHome())
	files, err := filepath.Glob(p.path("Proof", "*"))
	if err != nil || len(files) < 200 {
		t.Fatalf("only %d outlines: %v", len(files), err)
	}
	flow := filepath.Join(root, "examples", "flow")
	expect(t, unproved, "?ensures", func() { run([]string{"check", "--func", "Repeat", flow}) })
	for _, file := range files {
		t.Run(strings.TrimSuffix(filepath.Base(file), ".antt"), func(t *testing.T) {
			t.Parallel()
			if ok, log := p.run(file, "--allow-holes", "--no-advice"); !ok {
				t.Fatal(log)
			}
		})
	}
}

// The steps of a few new proofs. This needs no antt.
func TestAnttOutlineSteps(t *testing.T) {
	root := unproven(t)
	outline := func(pkg, name string) string {
		t.Helper()
		dir := filepath.Join(root, "examples", pkg)
		projectOutput(t, verified, "generate", "--func", name, dir)
		return contents(t, filepath.Join(dir, "proofs", name+".antt"))
	}
	containsAll(t, outline("flow", "Repeat"),
		"body : G.Loop1_body q w args o args.xs\n",
		"let at = index args.xs {i = u.loop1_index} test in\n",
		"(reads at now (readable args.xs start.part here.owned)",
		"goes_on at.inside here2.owned tt",
		"finishes here2.owned λ back can.\n",
		"ranges (unchanged start) tt\n")
	containsAll(t, outline("types", "RenameItems"),
		"(places at, (reads_own at now (writable ",
		"then = goes_on at.inside (after_store here.owned) (λ i2 i2<n. (?defined2, ?invariant_next));")
	containsAll(t, outline("pointers", "Count"), "continues ", "?decreases", "loops (record { apart = ?apart; full = ?full; part = ?part }) ?bounded_start (?invariant_start, ")
	containsAll(t, outline("tasks/fill", "Fill"), "let all = along_start ", "starts_one ", "waits_along ", "?promised")
	// Too long to be one readable proof
	containsAll(t, outline("gobra/issues/000006", "foo"), "?rest")
}

func TestAnttRejects(t *testing.T) {
	needsAntt(t)
	t.Run("projects", rejectProjectProofs)
	root := moduleCopy(t)
	for _, tc := range []struct{ pkg, name, file, from, to string }{
		{"first", "First", "example.go", "xs[0]", "xs[1]"},
		{"higher", "First", "example.go", "return xs[0]", "return xs[1]"},
		{"ownership", "First", "ownership.go", "return xs[0]", "return xs[1]"},
		{"ownership", "SetFirst", "ownership.go", "xs[0] = x", "xs[0] = x+1"},
		{"ownership", "Push", "ownership.go", "return append(xs, x)", "return append(xs, x+1)"},
		{"values", "Head", "example.go", "return xs[0]", "return xs[1]"},
		{"values", "FirstPoint", "example.go", "range points {\n\t\treturn p", "range points {\n\t\treturn Point{X: p.X}"},
		{"values", "Replace", "example.go", "xs[i] = value", "xs[i] = previous"},
		{"flow", "Mark", "flow.go", "0, v, -1", "0, v, 1"},
		{"asserts", "Ends", "asserts.goverify", "assert xs[1] <= xs[2]", "assert xs[1] < xs[2]"},
		{"allocation", "Singleton", "buffer.go", "return append(buf, x)", "return append(buf, x+1)"},
		{"allocation", "Pair", "buffer.go", "buf = append(buf, y)", "buf = append(buf, x)"},
		{"allocation", "Zeros", "buffer.go", "return make([]int, n)", "return make([]int, n+1)"},
		{"overflow", "Next", "example.goverify", "result == x + 1", "result == x + 2"},
		{"pointers", "Swap", "example.go", "*p, *q = *q, *p", "*p, *q = *q, *q"},
		{"pointers", "Count", "example.go", "*p += 1", "*p += 2"},
		{"indexed", "Min", "example.go", "xs[i] < m", "m < xs[i]"},
		{"helper", "Min", "example.go", "smaller(m, xs[i])", "smaller(m, m)"},
		{"contents", "Clamp", "contents.go", "\t\tif xs[i] < 0 {\n\t\t\txs[i] = 0", "\t\tif xs[i] < 0 {\n\t\t\txs[i] = 1"},
		{"values", "MoveAll", "example.go", "points[i].X += delta", "points[i].Y += delta"},
		{"everyday", "Rows", "literals.go", "m[0][1] = 5", "m[1][1] = 5"},
		{"", "parser.pop@functional", "parser.go", "p.at++", "p.at += 2"},
		{"", "parser.pop@safety", "parser.goverify", "p.at < len(p.toks) - 1", "p.at < len(p.toks)"},
		{"", "parser.eat@functional", "parser.go", "p.cur().text != s", "p.cur().text == s"},
		{"", "parser.eat@safety", "parser.goverify", "requires s != \"\"\n    ensures p.toks == old(p.toks)\n}", "ensures p.toks == old(p.toks)\n}"},
		{"", "scanTokens", "scan.go", "if t == token.EOF {\n\t\t\tbreak", "if t != token.EOF {\n\t\t\tbreak"},
		{"ranged", "Min", "example.go", "if v < m", "if v > m"},
		{"ownership", "Collect", "ownership.go", "Push(b.Items, x)", "Push(b.Items, x+1)"},
		{"ownership", "Reuse", "ownership.go", "b.Items[0] = x", "b.Items[0] = y"},
		{"everyday", "Between", "calls.go", "return i >= 0 && i < len(xs)", "return i >= 0 && i <= len(xs)"},
		{"everyday", "Search", "calls.go", "found = i > 0 && ", "found = "},
		{"everyday", "Max", "literals.go", "if x > best", "if x < best"},
		{"everyday", "Ages", "maps.go", "\"ann\": 41", "\"ann\": 42"},
		{"everyday", "Registry.Register", "maps.go", "if r.byName == nil", "if r.byName != nil"},
		{"pointers", "Raise", "example.go", "d.limit = limit\n\treturn d", "d.limit = 0\n\treturn d"},
		{"methods", "Cursor.Count", "example.goverify", "invariant 0 <= n && n <= done", "invariant 0 <= n && n < done"},
		{"methods", "Cursor.Take", "example.go", "c.Pos.At++\n\treturn v", "c.Pos.At--\n\treturn v"},
		{"contents", "Contains", "contents.go", "if xs[i] == x {\n\t\t\treturn true", "if xs[i] != x {\n\t\t\treturn true"},
		{"contents", "IndexByte", "contents.go", "if s[i] == c {\n\t\t\treturn i\n", "if s[i] == c {\n\t\t\treturn 0\n"},
		{"contents", "Append", "contents.goverify", "seq(result) == old(seq(xs)) + seq[int]{x}", "seq(result) == seq[int]{x} + old(seq(xs))"},
		{"contents", "Swap", "contents.go", "xs[i], xs[j] = xs[j], xs[i]", "xs[i], xs[j] = xs[j], xs[j]"},
		{"flow", "FirstPositive", "flow.go", "if xs[index] <= 0", "if xs[index] < 0"},
		{"flow", "Find", "flow.goverify", "ensures found implies 0 <= index && index < len(xs)", "ensures found implies 0 < index && index < len(xs)"},
		{"asserts", "Max", "asserts.goverify", "assert x <= m", "assert x < m"},
		{"types", "SetCell", "arrays.go", "g.Rows[1][0] = 7", "g.Rows[0][0] = 7"},
		{"types", "AddItem", "references.goverify", "result.Items[len(m.Items)].Items == item.Items", "result.Items[len(m.Items)].Items == m.Items"},
		{"types", "Named.Rename", "references.go", "n.Head = id", "n.Head = 0"},
		{"types", "Find", "references.go", "return kid, ok", "return t, ok || kid == nil"},
		{"allocation", "Push", "buffer.goverify", "requires write(xs[:cap(xs)]) && len(xs) < 1024", "requires write(xs) && len(xs) < 1024"},
		{"allocation", "Collect", "buffer.go", "buf = append(buf, x)", "buf = append(buf, x+1)"},
		{"recursion", "Sum", "recursion.go", "total += x", "total -= x"},
		{"recursion", "Count", "recursion.go", "if x == v", "if x != v"},
		{"recursion", "CountBoth", "recursion.go", "return Count(xs, v) + Count(ys, v)", "return Count(xs, v) + Count(xs, v)"},
		{"recursion", "Triangle", "recursion.go", "total += i + 1", "total += i"},
		{"everyday", "Both", "calls.go", "positive(b), !(a == 0", "positive(b), (a == 0"},
		{"everyday", "Number", "calls.go", "return len(s) != 0 && digit(s[0])", "return len(s) != 0 && !digit(s[0])"},
		{"everyday", "Names", "maps.go", "names[2] = \"two\"", "names[1] = \"two\""},
		{"everyday", "Pointers", "literals.go", "return []*Pair{{\"a\", n}, nil}", "return []*Pair{{\"a\", 0}, nil}"},
		{"everyday", "Primes", "literals.go", "return []int{2, 3, 5, 7}", "return []int{2, 3, 5, 9}"},
		{"everyday", "Sparse", "literals.go", "return []int{3: 1, 0: 9}", "return []int{3: 9, 0: 1}"},
		{"flow", "Contains", "flow.go", "return found\n", "return !found\n"},
		{"flow", "Repeat", "flow.go", "if previous != current", "if previous == current"},
		{"ownership", "Pair", "ownership.go", "items = Push(items, y)", "items = Push(items, x)"},
		{"ownership", "ReadThenWrite", "ownership.go", "SetFirst(b.Items, y)", "SetFirst(b.Items, x)"},
		{"ownership", "Reset", "ownership.go", "moved := items\n\titems = make([]int, 1)\n", "items = make([]int, 1)\n\tmoved := items\n"},
		{"pointers", "Order", "example.go", "if a > b", "if a < b"},
		{"types", "IsZero", "arrays.go", "return a == [3]int{}", "return a != [3]int{}"},
		{"types", "SetCopy", "arrays.go", "a[i] = x\n\treturn a", "a[i] = 0\n\treturn a"},
		{"types", "Fields", "arrays.go", "rows[i][1] = 5", "rows[i][0] = 5"},
		{"types", "SetRow", "references.go", "rows[i] = row", "rows[0] = row"},
		{"types", "Mark", "references.go", "seen[key] = true", "seen[key] = old"},
		{"types", "Second", "references.go", "return l.Tail.Head", "return l.Head"},
		{"types", "RenameItems", "references.go", "m.Items[i].Name = name", "m.Items[i].Name = \"\""},
		{"values", "Label", "example.go", "if ok {\n\t\treturn v", "if !ok {\n\t\treturn v"},
		{"", "parser.want@functional", "parser.go", "if !p.eat(s) {\n\t\tfail", "if p.eat(s) {\n\t\tfail"},
		{"", "parser.want@safety", "parser.go", "if !p.eat(s) {\n\t\tfail", "if p.eat(s) {\n\t\tfail"},
		{"", "appendToken@functional", "parser.goverify", "ensures result[len(tokens)] == next", "ensures result[0] == next"},
		{"asserts", "Clamp", "asserts.go", "x = lo", "x = hi"},
		{"asserts", "Counter.Add", "asserts.go", "c.N += n", "c.N -= n"},
		{"asserts", "OrNew", "asserts.go", "if c == nil", "if c != nil"},
		{"asserts", "Reset", "asserts.go", "xs[0] = 7", "xs[0] = 8"},
		{"asserts", "Second", "asserts.go", "return p.next.value", "return p.value"},
		{"asserts", "Twice", "asserts.go", "c.Add(3)", "c.Add(4)"},
		{"everyday", "Either", "calls.go", "positive(a) || positive(b)", "positive(a) && positive(b)"},
		{"everyday", "Empty", "literals.go", "[]string{}", "[]string{\"\"}"},
		{"everyday", "Escalate", "constants.go", "const step = 1", "const step = 2"},
		{"everyday", "Fits", "constants.go", "n <= math.MaxInt32", "n <= math.MaxInt16"},
		{"everyday", "Fresh", "maps.go", "return make(map[string]int)", "return map[string]int{\"\": 1}"},
		{"everyday", "One", "maps.go", "m[key] = n\n\treturn m", "m[key] = n + 1\n\treturn m"},
		{"everyday", "Pairs", "literals.go", "Value: n", "Value: n + 1"},
		{"everyday", "Slots", "constants.go", "return 2 * n", "return 3 * n"},
		{"everyday", "Swap", "maps.go", "x: y, y: x", "x: x, y: x"},
		{"everyday", "Third", "literals.go", "[]int{a, b, c}", "[]int{a, c, b}"},
		{"everyday", "Timeout", "constants.go", "Retries * time.Minute", "Retries * time.Second"},
		{"everyday", "digit", "calls.go", "b <= '9'", "b < '9'"},
		{"everyday", "positive", "calls.go", "return n > 0", "return n >= 0"},
		{"everyday", "same", "calls.go", "return a == b", "return a != b"},
		{"closures", "Total.add", "closures.go", "total += x", "total -= x"},
		{"closures", "Total", "closures.go", "return add(b)", "return add(a)"},
		{"closures", "Bump.bump", "closures.go", "c.Calls++", "c.Calls--"},
		{"closures", "Bump", "closures.go", "\tbump()\n\tbump()", "\tbump()"},
		{"closures", "Factorial.fact", "closures.go", "return n * fact(n-1)", "return fact(n-1)"},
		{"closures", "Factorial", "closures.go", "return fact(n)", "return n * fact(n)"},
		{"closures", "Above.check", "closures.go", "if x <= limit", "if x < limit"},
		{"closures", "Above", "closures.goverify", "forall i in 0..len(xs) { xs[i] > limit }", "forall i in 0..len(xs) { xs[i] < limit }"},
		{"closures", "Last.get", "closures.go", "return i }", "return i + 1 }"},
		{"closures", "Last", "closures.goverify", "result == len(xs) - 1", "result == len(xs)"},
		{"closures", "Nested.twice.plus", "closures.go", "return x + y + b", "return x - y + b"},
		{"closures", "Nested.twice", "closures.go", "return plus(x)", "return plus(b)"},
		{"closures", "Nested.2", "closures.go", "return a - y", "return y - a"},
		{"closures", "Nested", "closures.go", "(twice(b))", "(twice(a))"},
		{"closures", "Adder.1", "closures.go", "return a + b }", "return a - b }"},
		{"closures", "Adder", "closures.goverify", "result != nil", "result == nil"},
		{"callbacks", "Map", "callbacks.go", "xs[i] = f(xs[i])", "xs[i] = f(f(xs[i]))"},
		{"callbacks", "Shift", "callbacks.goverify", "old(xs[i]) + n", "old(xs[i]) - n"},
		{"callbacks", "Shift.1@Pure", "callbacks.go", "return x + n", "return x - n"},
		{"callbacks", "double", "callbacks.go", "return 2 * x", "return 3 * x"},
		{"callbacks", "double@Pure", "callbacks.goverify", "{ return 2 * x }", "{ return 3 * x }"},
		{"callbacks", "Double", "callbacks.goverify", "2 * old(xs[i])", "3 * old(xs[i])"},
		{"callbacks", "Compose", "callbacks.goverify", "result.value(x) == g.value(f.value(x))", "result.value(x) == f.value(g.value(x))"},
		{"callbacks", "Compose.1@Pure", "callbacks.go", "g(f(x))", "f(g(x))"},
		{"callbacks", "Least", "callbacks.go", "m = i\n", "m = 0\n"},
		{"callbacks", "Largest", "callbacks.goverify", "xs[i] <= xs[result]", "xs[i] < xs[result]"},
		{"callbacks", "Largest.1@Order", "callbacks.go", "return a > b", "return a >= b"},
		{"callbacks", "Each", "callbacks.go", "visit(x)", "visit(x + 1)"},
		{"callbacks", "Sum", "callbacks.go", "return total\n", "return total + 1\n"},
		{"callbacks", "Sum.1@Adder", "callbacks.go", "total += x", "total -= x"},
		{"callbacks", "Sum.1.func@Adder", "callbacks.goverify", "implement Adder {", "memory { if total > 0 { owns &total } } implement Adder {"},
		{"callbacks", "Counter", "callbacks.go", "n := start", "n := start + 1"},
		{"callbacks", "Counter.1@Next", "callbacks.go", "n++", "n += 2"},
		{"callbacks", "Counter.1.func@Next", "callbacks.goverify", "implement Next {", "memory { if n > 0 { owns &n } } implement Next {"},
		{"callbacks", "Three", "callbacks.go", "\tnext()\n\tnext()\n", "\tnext()\n"},
		{"state", "twice", "state.go", "return x + x", "return x + 1"},
		{"state", "init.1", "state.go", "squares[i] = i * i", "squares[i] = i + i"},
		{"state", "init.2", "state.go", "Next() // skips a number", "Next(); Next()"},
		{"state", "package", "state.go", "var next = reserved + 1", "var next = reserved"},
		{"state", "Next", "state.go", "\tnext++\n", ""},
		{"state", "Pair", "state.go", "b := Next()", "b := a"},
		{"state", "Square", "state.goverify", " && table(squares)\n    ensures result", "\n    ensures result"},
		{"state", "Skip", "state.go", "advance(&next, n)", "advance(&next, n+1)"},
		{"state", "advance", "state.go", "*p += n", "*p -= n"},
		{"state", "Issue", "state.go", "\ttake()\n\treturn", "\treturn"},
		{"state", "Issue.take", "state.go", "return Next() }", "Next(); return Next() }"},
		{"panics", "At", "panics.goverify", "    requires i in 0..len(xs)\n", ""},
		{"panics", "Light.Next", "panics.goverify", "l <= Yellow", "l <= Yellow + 1"},
		{"panics", "Index", "panics.goverify", "    requires exists i in 0..len(xs) { xs[i] == x }\n", ""},
		{"panics", "Register", "panics.goverify", " && !handlers[slot].used", ""},
		{"panics", "registerAll", "panics.go", "Register(1,", "Register(0,"},
		{"defers", "Account.lock", "defers.go", "a.locked = true", "a.locked = false"},
		{"defers", "Account.unlock", "defers.goverify", " && a.locked\n    ensures !a.locked", "\n    ensures !a.locked"},
		{"defers", "Account.Withdraw", "defers.go", "	defer a.unlock()\n", ""},
		{"defers", "Printer.restore", "defers.goverify", "p.indent == indent &&", "p.indent == indent + 1 &&"},
		{"defers", "Printer.newline", "defers.go", "p.column = p.indent }", "p.column = 0 }"},
		{"defers", "Printer.Block", "defers.goverify", "p.column == old(p.indent) + 4", "p.column == old(p.indent)"},
		{"defers", "Share", "defers.go", "	defer func()", "	func()"},
		{"defers", "Share.1", "defers.go", "percent > 100", "percent > 101"},
		{"defers", "Printer.Print", "defers.go", "	if stats != nil {\n		defer count(stats)\n	}\n", "	defer count(stats)\n"},
		{"defers", "Find", "defers.go", "	defer count(stats)\n	for", "	for"},
		{"defers", "count", "defers.go", "*n++", "*n--"},
		{"switches", "Days", "switches.go", "case 4, 6, 9, 11:", "case 4, 6, 11:"},
		{"switches", "Grade", "switches.go", "points >= 50", "points >= 51"},
		{"switches", "Access", "switches.go", "admin = true\n\t\tfallthrough", "admin = true"},
		{"switches", "Queue.grow", "switches.go", "q.size++", "q.size--"},
		{"switches", "Queue.Grow", "switches.go", "switch q.grow()", "q.grow()\n\tswitch q.grow()"},
		{"switches", "Largest", "switches.go", "case x < 0:\n\t\t\tcontinue", "case x < 0:\n\t\t\treturn"},
		{"switches", "Size", "switches.go", "return len(v)\n\tcase []int", "return len(v) + 1\n\tcase []int"},
		{"appends", "Clone", "appends.go", "append([]int(nil), xs...)", "append([]int(nil), xs[:len(xs)/2]...)"},
		{"appends", "Concat", "appends.go", "append(out, ys...)", "append(out, xs...)"},
		{"appends", "Interval", "appends.go", "append(xs, low, high)", "append(xs, high, low)"},
		{"appends", "Twice", "appends.goverify", "result[len(xs) + i] == old(xs[i])", "result[len(xs) + i] == old(xs[0])"},
		{"appends", "Line", "appends.go", "append(buf, text...)", "append(buf[:0], text...)"},
		{"appends", "Ends", "appends.go", "e.From, e.To)", "e.To, e.From)"},
		{"ranges", "Count", "ranges.go", "done++", "done += 2"},
		{"ranges", "Last", "ranges.go", "i := -1", "i := 0"},
		{"ranges", "Zero", "ranges.go", "a[i] = 0", "a[i] = i"},
		{"ranges", "LargestKey", "ranges.go", "k > largest", "k < largest"},
		{"ranges", "Contains", "ranges.go", "v == x", "v != x"},
		{"ranges", "Reset", "ranges.go", "m[k] = 0", "m[k]++"},
		{"copies", "Fill", "copies.go", "copy(dst, src)", "copy(dst, dst)"},
		{"copies", "Shift", "copies.go", "copy(xs[1:], xs)", "copy(xs, xs[1:])"},
		{"copies", "Clone", "copies.go", "copy(out, xs)", "copy(out, out)"},
		{"copies", "Bytes", "copies.goverify", "result[i] == s[i]", "result[i] == s[0]"},
		{"copies", "Overwrite", "copies.goverify", "b[i] == s[i]", "b[i] == s[0]"},
		{"copies", "Window", "copies.go", "xs[1:3:3]", "xs[1:3]"},
		{"mutexes/account", "New", "account.go", "Account{id: id}", "Account{id: id, balance: -1}"},
		{"mutexes/account", "Account.Withdraw", "account.go", "a.balance < amount", "a.balance > amount"},
		{"mutexes/account", "Transfer", "account.go", "to.id < from.id", "to.id > from.id"},
		{"mutexes/account", "Account.lock", "account.goverify", "    ensures held(&a.mu) &&", "    ensures"},
		{"mutexes/account", "Account.Close", "account.go", "\ta.mu.Unlock()\n\treturn rest", "\treturn rest"},
		{"mutexes/counter", "Increase", "counter.go", "*x++\n\tmu.Unlock()", "mu.Unlock()\n\t*x++"},
		{"mutexes/counter", "Twice", "counter.go", "\tgo Increase(&mu, &x)\n}", "\tgo Increase(&mu, &x)\n\tx = 0\n}"},
		{"mutexes/counter", "Read", "counter.go", "\tdefer mu.Unlock()\n", ""},
		{"mutexes/counter", "Start", "counter.go", "\t}()\n}", "\t}()\n\tx++\n}"},
		{"mutexes/counter", "Start.1", "counter.goverify", "func 1() { borrows write(&x) }", "func 1() { borrows read(&x) }"},
		{"mutexes/counter", "Many", "counter.go", "\t\tgo Increase(&mu, &x)", "\t\tx++\n\t\tgo Increase(&mu, &x)"},
		{"mutexes/counter", "Repeat", "counter.go", "\t\tIncrease(mu, x)", "\t\tmu.Lock()\n\t\tIncrease(mu, x)\n\t\tmu.Unlock()"},
		{"mutexes/counter", "Add", "counter.goverify", "invariant write(x) && x != nil", "invariant true"},
		{"tasks/fill", "fill", "fill.go", "xs[i] = v", "xs[i] = i"},
		{"tasks/fill", "Fill", "fill.go", "\twg.Wait()\n", ""},
		{"tasks/fill", "Fill", "fill.go", "fill(xs[mid:], v)", "fill(xs[mid-1:], v)"},
		{"tasks/fill", "Fill", "fill.go", "\twg.Wait()\n", "\twg.Wait()\n\txs[0]++\n"},
		{"tasks/fill", "Fill.1", "fill.goverify", "borrows write(xs[:mid])", "borrows read(xs[:mid])"},
		{"tasks/squares", "Squares", "squares.goverify", "invariant write(ys[n:])", "invariant write(ys)"},
		{"tasks/squares", "Squares.1", "squares.go", "xs[i] * xs[i]", "xs[i] + xs[i]"},
		{"tasks/tally", "Count", "tally.go", "wg.Wait()\n\tt.mu.Lock()", "t.mu.Lock()\n\twg.Wait()"},
		{"tasks/tally", "Count.1", "tally.go", "{ t.Vote() }", "{ t.votes++ }"},
		{"tasks/tally", "Tally.Vote", "tally.go", "t.votes++\n\tt.mu.Unlock()", "t.votes++"},
		{"tasks/workers", "set", "workers.goverify", "*x == v)", "*x == v + 1)"},
		{"tasks/workers", "Pair", "workers.go", "wg.Add(2)", "wg.Add(1)"},
		{"tasks/workers", "Pair", "workers.go", "wg.Add(2)", "wg.Add(3)"},
		{"tasks/workers", "Pair.1", "workers.goverify", "b == v + 1)", "b == v)"},
		{"tasks/workers", "fill", "workers.go", "xs[i] = v", "xs[i] = i"},
		{"tasks/workers", "Fill", "workers.go", "min(i+chunk, len(xs))", "min(i+chunk+1, len(xs))"},
		{"tasks/workers", "Doubled", "workers.go", "wg.Add(len(xs))", "wg.Add(len(xs)+1)"},
		{"tasks/workers", "Doubled.1", "workers.go", "ys[i] = 2 * x", "ys[i] = x"},
		{"mutexes/cache", "package", "cache.goverify", "return m != nil &&", "return 0 in m &&"},
		{"mutexes/cache", "Square", "cache.go", "square := n * n", "square := n + n"},
		{"mutexes/cache", "Warm", "cache.goverify", "func Warm(a, b int) {\n    requires shared(&cacheLock)", "func Warm(a, b int) {"},
		{"labels", "Indent", "labels.go", "break scan", "continue scan"},
		{"labels", "FirstNew", "labels.go", "x == y", "x != y"},
		{"labels", "Pair", "labels.go", "break search", "continue search"},
		{"variadic", "Max", "variadic.go", "if y > x", "if y < x"},
		{"variadic", "Highest", "variadic.go", "Max(a, b, c)", "Max(a, b, b)"},
		{"variadic", "Largest", "variadic.go", "Max(0, xs...)", "Max(0)"},
		{"variadic", "Clear", "variadic.go", "xs[i] = 0", "xs[i] = 1"},
		{"variadic", "Wipe", "variadic.go", "\tClear(xs...)\n", ""},
		{"variadic", "First", "variadic.go", "return values[0]", "return nil"},
		{"variadic", "Mixed", "variadic.go", "First(7, \"seven\", nil)", "First(\"seven\", 7, nil)"},
		{"variadic", "pair", "variadic.go", "return 3, 8", "return 8, 3"},
		{"variadic", "Spread", "variadic.go", "Max(pair())", "Max(3)"},
		{"variadic", "Log.Add", "variadic.go", "l.lines += len(lines)", "l.lines++"},
		{"variadic", "Log.Session", "variadic.go", "defer l.Add(\"bye\", name)", "defer l.Add(\"bye\")"},
		{"program", "init", "program.go", "weights[0] + weights[1]", "weights[0] + weights[0]"},
		{"program", "share", "program.goverify", "    requires total == 10\n    ensures result", "    ensures result"},
		{"program", "main", "program.go", "share(5)", "share(6)"},
		{"program", "package", "program.go", "int{2, 3, 5}", "int{2, 3, 4}"},
		{"program", "package.main", "program.goverify", "write(&half)\n    ensures total == 10", "write(&half)"},
		{"interfaces", "Max.Join@Maximum", "joiner.go", "if m < o", "if m > o"},
		{"interfaces", "Join3", "joiner.goverify", " && sametype(x, z)", ""},
		{"interfaces", "sum.Zero@Operator", "monoid.go", "return 0", "return 1"},
		{"interfaces", "sum.Combine@Operator", "monoid.go", "return a + b", "return a - b"},
		{"interfaces", "sum@Adding", "monoid.goverify", "implement Operator for (s sum) {\n", "implement Operator for (s sum) {\n    requires s > 0\n"},
		{"interfaces", "sum.Zero@Adding", "monoid.goverify", "ensures result == 0", "ensures result == 1"},
		{"interfaces", "sum.Combine@Adding", "monoid.goverify", "result == a + b }\n}", "result == a - b }\n}"},
		{"interfaces", "product.Zero@Operator", "monoid.go", "return 1", "return 0"},
		{"interfaces", "product.Combine@Operator", "monoid.go", "return a * b", "return a + b"},
		{"interfaces", "Fold", "monoid.go", "m.Combine(out, x)", "m.Combine(x, out)"},
		{"interfaces", "Total", "monoid.go", "Fold(sum(0), xs)", "Fold(product(0), xs)"},
		{"interfaces", "Flip", "monoid.goverify", " && commutative(func(x int, y int) int { return m.combine(x, y) })", ""},
		{"interfaces", "Double", "monoid.goverify", "requires m is Adding", "requires m is Operator"},
		{"interfaces", "Added", "monoid.goverify", "return a + b", "return a - b"},
		{"interfaces", "number.Less@Keyed", "ordered.go", "return n < other", "return n <= other"},
		{"interfaces", "percent.Less@Keyed", "ordered.goverify", "    requires 0 <= p && p <= 100\n", ""},
		{"interfaces", "Largest", "ordered.go", "best = i\n", "best = 0\n"},
		{"interfaces", "counter@Stream", "stream.goverify", "requires 0 <= c.f && c.f <= c.max", "requires 0 <= c.f"},
		{"interfaces", "counter.hasNext@Stream", "stream.go", "return c.f < c.max", "return c.f <= c.max"},
		{"interfaces", "counter.next@Stream", "stream.go", "c.f++", "c.f += 2"},
		{"interfaces", "limited@Stream", "stream.goverify", "requires l.n >= 0 && l.src is Stream", "requires l.src is Stream"},
		{"interfaces", "limited.hasNext@Stream", "stream.go", "l.n > 0 && l.src.hasNext()", "l.n > 0 || l.src.hasNext()"},
		{"interfaces", "limited.next@Stream", "stream.goverify", "return l.src.depth() + 1", "return l.src.depth()"},
		{"interfaces", "Skip", "stream.goverify", "borrows write(s) && write(t)", "borrows write(s) && read(t)"},
		{"interfaces", "Two", "stream.go", "return c.max - c.f", "return c.f - c.max"},
		{"interfaces", "Drain", "stream.go", "s.next()\n\t\tn++", "n++"},
		{"interfaces", "FirstTwo", "stream.go", "&limited{c, 2}", "&limited{c, 3}"},
		{"models", "Mirror", "tree.go", "n.Right, n.Left\n", "n.Left, n.Right\n"},
		{"models", "Twice", "tree.go", "\tMirror(n)\n\tMirror(n)\n", "\tMirror(n)\n"},
		{"models", "Root", "tree.go", "return n.Value, true", "return n.Value, false"},
		{"models", "First", "model.goverify", "return some(s[0])", "return none"},
		{"models", "Swap", "stack.go", "s.Push(x)\n\ts.Push(y)", "s.Push(y)\n\ts.Push(x)"},
		{"models", "bounded@Model", "stack.goverify", "b.size <= 8", "b.size <= 9"},
		{"models", "bounded.Push@Model", "model.goverify", "return s + seq[T]{x}", "return seq[T]{x} + s"},
		{"models", "bounded.Pop@Model", "stack.go", "b.size--", "b.size -= 2"},
		{"readers", "source@Finite", "readers.goverify", " && s.pos <= len(s.data)", ""},
		{"readers", "source.Read@Finite", "readers.go", "s.pos++", "s.pos += 2"},
		{"readers", "Count", "readers.go", "n += k", "n -= k"},
		{"external", "FirstPart", "prefix.go", "parts[0]", "parts[1]"},
		{"external", "PrefixLength", "prefix.go", "return len(prefix)", "return len(text)"},
		{"flow", "Swap", "flow.go", "= p.Y, p.X", "= p.X, p.Y"},
		{"helper", "smaller", "example.go", "if a < b {\n\t\treturn a", "if a > b {\n\t\treturn a"},
		{"methods", "Bookmark.Current", "example.go", "if b.Start == nil", "if b.Start != nil"},
		{"methods", "Cursor.Current", "example.go", "return c.Tokens[c.Pos.At]", "return c.Tokens[0]"},
		{"methods", "Table.Current", "example.go", "return t.Values[t.Key]", "return t.Values[\"\"]"},
		{"pointers", "Both", "example.go", "n: 5, limit: 9", "n: 4, limit: 9"},
		{"pointers", "Boxed", "example.go", "*p + 1", "*p + 2"},
		{"pointers", "Counter.OrNew", "example.go", "\t}\n\treturn c\n}", "\t}\n\treturn NewCounter(limit)\n}"},
		{"pointers", "Counter.Step", "example.go", "if c.n >= c.limit", "if c.n > c.limit"},
		{"pointers", "NewCounter", "example.go", "return &Counter{limit: limit}", "return &Counter{n: limit}"},
		{"types", "Bump", "arrays.go", "p[i] += 1", "p[i] += 2"},
		{"types", "Changed", "arrays.go", "b[1] = 12", "b[1] = 0"},
		{"types", "Clear", "references.go", "*p = nil", "*p = (*p)[:0]"},
		{"types", "Days", "arrays.go", "31, 28, 31, 30", "31, 29, 31, 30"},
		{"types", "FirstItem", "references.go", "m.Items[0].Name", "\"\""},
		{"types", "FirstKid", "references.go", "return t.Kids[0]", "return t"},
		{"types", "InnerSize", "references.go", "s.Inner[name].Size", "s.Size"},
		{"types", "Push", "references.go", "Tail: l}", "Tail: nil}"},
		{"types", "Row", "references.go", "return rows[i]", "return rows[0]"},
		{"types", "SameArray", "arrays.go", "return a == b", "return a != b"},
		{"types", "SetInner", "references.go", "s.Inner[name] = inner", "s.Inner[name] = s"},
		{"types", "Square.Area", "interfaces.go", "s.Side * s.Side", "s.Side + s.Side"},
		{"types", "Sum", "arrays.go", "n += int(x)", "n += 2 * int(x)"},
		{"types", "Third", "arrays.go", "return a[2]", "return a[1]"},
		{"values", "Count", "example.go", "m[key]++", "m[key] += 2"},
		{"values", "Enabled", "primitives.go", "active && !disabled", "active && disabled"},
		{"values", "FirstByte", "primitives.go", "return s[0]", "return s[1]"},
		{"values", "IsASCII", "primitives.go", "r < 128", "r < 127"},
		{"values", "Less32", "primitives.go", "bool { return x < y }", "bool { return x <= y }"},
		{"values", "Move", "example.go", "p.X = p.X + delta", "p.X = p.X - delta"},
		{"values", "MoveCopy", "example.go", "p.X = x\n", "p.X = 0\n"},
		{"values", "MoveTwice", "example.go", "Move(p, delta)\n\tMove(p, delta)", "Move(p, delta)"},
		{"values", "NewPoint", "example.go", "Point{X: x}", "Point{X: 0}"},
		{"values", "Next8", "primitives.go", "func Next8(x int8) int8      { return x + 1 }", "func Next8(x int8) int8 { return x - 1 }"},
		{"values", "NextU8", "primitives.go", "func NextU8(x uint8) uint8     { return x + 1 }", "func NextU8(x uint8) uint8 { return x - 1 }"},
		{"values", "Offset", "primitives.go", "p + uintptr(n)", "p - uintptr(n)"},
		{"values", "Put", "example.go", "m[key] = value", "m[\"\"] = value"},
		{"values", "Smaller32", "primitives.go", "uint32 {\n\tif x < y", "uint32 {\n\tif x > y"},
		{"values", "Twice64", "primitives.go", "return x * 2", "return x * 3"},
		{"", "specKey", "named.go", "return function + \"@\" + spec", "return spec + \"@\" + function"},
		{"aliases", "AppendInPlace", "aliases.go", "return append(xs, v)", "return append(xs, v+1)"},
		{"aliases", "Overlap", "aliases.go", "tail := xs[2:]\n\treturn middle", "tail := xs[1:]\n\treturn middle"},
		{"aliases", "WriteThrough", "aliases.go", "middle[1] = v", "middle[0] = v"},
		{"contents", "Count", "contents.go", "counts[word]++", "counts[word] += 2"},
		{"contents", "Put", "contents.go", "xs[i] = v\n", "xs[i] = i\n"},
		{"contents", "Remember", "contents.go", "counts[word] = 0", "counts[\"\"] = 0"},
		{"everyday", "Count", "maps.go", "return counts\n", "return nil\n"},
		{"everyday", "NameOf", "constants.go", "return Name(s)", "return Anonymous"},
		{"everyday", "Tail", "literals.go", "return xs[1:]", "return xs[:4]"},
		{"everyday", "Window", "literals.go", "return window[1]", "return window[0]"},
		{"types", "AsShape", "interfaces.go", "var s Shape = sq", "var s Shape = Square{}"},
		{"types", "Boxed", "interfaces.go", "func Boxed(p *Point) any { return p }", "func Boxed(p *Point) any { return nil }"},
		{"types", "Check", "interfaces.go", "return err != nil", "return err == nil"},
		{"types", "Collect", "interfaces.go", "return append(list, x)", "return append(list, x+1)"},
		{"types", "Configure", "references.go", "if s.Handle == nil", "if s.Handle != nil"},
		{"types", "Fail", "interfaces.go", "e.Err = code", "e.Err = nil"},
		{"types", "Must", "interfaces.go", "return v.(string)", "return v.(string) + \"!\""},
		{"types", "Owner", "references.go", "return m[p]", "return m[p] + 1"},
		{"types", "Report", "interfaces.go", "if n == 0 {\n\t\terr", "if n != 0 {\n\t\terr"},
		{"types", "Same", "interfaces.go", "AsShape(sq).(Square).Side", "AsShape(Square{}).(Square).Side"},
		{"types", "Scratch", "arrays.go", "buf[3] + buf[0]", "buf[2] + buf[0]"},
		{"types", "Side", "interfaces.go", "if !ok {\n\t\treturn 0", "if !ok {\n\t\treturn 1"},
		{"types", "Store", "interfaces.go", "e.Value = x", "e.Value = nil"},
		{"types", "Unpack", "interfaces.go", "return -1", "return 5"},
		{"values", "Imaginary", "primitives.go", "return imag(z)", "return real(z)"},
		{"values", "Invert16", "primitives.go", "return ^x", "return x"},
		{"values", "Join", "primitives.go", "return a + b }", "return b + a }"},
		{"values", "MakeComplex", "primitives.go", "return complex(x, y)", "return complex(y, x)"},
		{"values", "Mask", "primitives.go", "return x & 255", "return x | 255"},
		{"values", "Mix64", "primitives.go", "return x ^ y", "return x &^ y"},
		{"values", "Negate16", "primitives.go", "{ return -x }", "{ return x }"},
		{"values", "Quotient", "primitives.go", "return x / y", "return x % y"},
		{"values", "Scale32", "primitives.go", "return x * y", "return x + y"},
		{"values", "Sum64", "primitives.go", "y float64) float64          { return x + y }", "y float64) float64 { return x - y }"},
		{"values", "Tail", "example.go", "return xs[1:]", "return xs[:1]"},
		{"", "appendToken@safety", "parser.goverify", "    requires len(tokens) < 16777216 || len(tokens) < cap(tokens)\n}", "}"},
		{"", "parser.cur@functional", "parser.go", "return p.toks[p.at]", "return p.toks[0]"},
		{"", "parser.cur@safety", "parser.go", "return p.toks[p.at]", "return p.toks[p.at+1]"},
	} {
		t.Run(tc.pkg+"/"+tc.name, func(t *testing.T) {
			dir := root
			if tc.pkg != "" {
				t.Parallel()
				dir = anttFixture(t, tc.pkg)
			}
			path := filepath.Join(dir, tc.file)
			before := contents(t, path)
			edit(t, path, tc.from, tc.to)
			if d := anttAlone(t, dir, tc.name); d.status != unproved || !strings.Contains(d.text, tc.name+".antt:") {
				t.Errorf("%s: %s", statusName(d.status), d.text)
			}
			write(path, before)
		})
	}
}

// edgesFixture is a module with testdata/antt and its proofs.
func edgesFixture(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	write(filepath.Join(root, "go.mod"), "module test.local/edges\n\ngo 1.24.4\n")
	if err := os.CopyFS(filepath.Join(root, "edges"), os.DirFS("testdata/antt")); err != nil {
		t.Fatal(err)
	}
	return filepath.Join(root, "edges")
}

// The false neighbors of the functions in testdata/antt.
var falseEdges = []struct{ name, fn, file, from, to string }{
	// A store that kept the old entry would change the length and nothing else.
	{"two entries", "Replaced", "edges.goverify", "size == 1", "size == 2"},
	{"key is gone", "Replaced", "edges.goverify", "&& has", "&& !has"},
	{"old value", "Replaced", "edges.goverify", "value == 0", "value == 1"},
	{"absent key", "Replaced", "edges.goverify", "&& !found", "&& found"},
	// With spare capacity append writes to a slice that may only be read.
	{"spare capacity", "Copied", "edges.goverify", "len(xs) == cap(xs) &&", "len(xs) < cap(xs) &&"},
	{"any capacity", "Copied", "edges.goverify", "len(xs) == cap(xs) && ", ""},
}

func TestAnttEdges(t *testing.T) {
	needsAntt(t)
	dir := edgesFixture(t)
	// Length uses one of two definitions that share a module, count and
	// count_is.
	for _, name := range []string{"Length", "Replaced", "Copied"} {
		t.Run(name, func(t *testing.T) {
			if d := anttAlone(t, dir, name); d.status != verified {
				t.Fatalf("%s: %s", statusName(d.status), d.text)
			}
		})
	}
	for _, tc := range falseEdges {
		t.Run(tc.name, func(t *testing.T) {
			path := filepath.Join(dir, tc.file)
			before := contents(t, path)
			edit(t, path, tc.from, tc.to)
			if d := anttAlone(t, dir, tc.fn); d.status != unproved || !strings.Contains(d.text, tc.fn+".antt:") {
				t.Errorf("%s: %s", statusName(d.status), d.text)
			}
			write(path, before)
		})
	}
}

// Named slots follow the Go layout. Reading the pointer alone must not
// suffice to justify a store, even with the field helpers.
func TestAnttFieldSlots(t *testing.T) {
	needsAntt(t)
	dir := anttFixture(t, "values")
	edit(t, filepath.Join(dir, "example.go"), "struct{ X, Y int32 }", "struct{ Y, X int32 }")
	projectOutput(t, verified, "check", "--func", "Move", dir)

	edit(t, filepath.Join(dir, "example.goverify"), "borrows write(p)", "borrows read(p)")
	if d := anttAlone(t, dir, "Move"); d.status != unproved || !strings.Contains(d.text, "Move.antt:") {
		t.Fatalf("read-only borrow: %s: %s", statusName(d.status), d.text)
	}
}

// A saved proof survives an edit that adds a local and reads the slice another
// way. It names the variables of the invariant, as the contract does, so a
// renamed accumulator needs the new name in both.
func TestAnttProofSurvivesGoEdits(t *testing.T) {
	needsAntt(t)
	dir := anttFixture(t, "ranged")
	goFile, spec := filepath.Join(dir, "example.go"), filepath.Join(dir, "example.goverify")
	proof := filepath.Join(dir, "proofs", "Min.antt")
	generated := filepath.Join(moduleRoot(dir), ".goverify", "antt", "src", "Generated", "examples_ranged_Min.antt")
	check := func() diagnostic {
		return diagnose(func() { run([]string{"check", "--func", "Min", dir}) })
	}
	projectOutput(t, verified, "generate", "--func", "Min", dir)
	original, module := contents(t, proof), contents(t, generated)
	edit(t, goFile, "m := xs[0]", "first := xs[0]\n\tm := first")
	projectOutput(t, verified, "generate", "--func", "Min", dir)
	if contents(t, proof) != original {
		t.Fatal("generation edited a proof")
	}
	if contents(t, generated) == module {
		t.Fatal("temporary variable missing from new model")
	}
	if d := check(); d.status != verified {
		t.Fatalf("%s: %s", statusName(d.status), d.text)
	}
	for _, name := range [][2]string{{"m := first", "best := first"}, {"return m", "return best"}, {"< m {", "< best {"}, {"m = ", "best = "}} {
		edit(t, goFile, name[0], name[1])
	}
	edit(t, spec, "], m)", "], best)")
	projectOutput(t, verified, "generate", "--func", "Min", dir)
	if d := check(); d.status != unproved || !strings.Contains(d.text, "Min.antt:") {
		t.Fatalf("renamed accumulator: %s: %s", statusName(d.status), d.text)
	}
	write(proof, strings.NewReplacer("s.m", "s.best", "u.m", "u.best", "{ m = ", "{ best = ").Replace(original))
	if d := check(); d.status != verified {
		t.Fatalf("renamed proof: %s: %s", statusName(d.status), d.text)
	}
}

// anttFile checks a file of testdata/antt, with text added at its end.
func anttFile(t *testing.T, name, more string) (bool, string) {
	t.Helper()
	c := &checker{}
	defer c.closeAntt()
	p := c.openAntt(t.TempDir())
	path := p.path("Proof", name)
	write(path, contents(t, filepath.Join("testdata", "antt", name+".antt"))+more)
	p.list()
	return p.run(path)
}

func TestAnttPermissions(t *testing.T) {
	needsAntt(t)
	if ok, log := anttFile(t, "Permissions", ""); !ok {
		t.Fatal(log)
	}
	// A rejected query cannot be used to manufacture a proof of Apart.
	if ok, log := anttFile(t, "Permissions", `
bad : A.Apart (P.access reader) (P.access writer)
bad = P.sound (P.apart reader writer) refl
`); ok || !strings.Contains(log, "bad") {
		t.Fatalf("overlapping read and write: %s", log)
	}
}

const sequentialLoops = `package loops

func Twice(n int) int {
	x := 0
	for i := 0; i < n; i++ {
		x = i
	}
	for i := 0; i < n; i++ {
		for j := 0; j < 3; j++ {
			x = one(j)
		}
	}
	return x
}

func Ranges(xs, ys []int) int {
	x := 0
	for i := range xs {
		x = xs[i]
	}
	if x > 0 {
		for _, y := range ys {
			x = y
		}
	}
	return x
}

func one(x int) int { return 1 }
`

const sequentialContracts = `package loops

func Twice(n int) int {
	requires 0 <= n
	loop 1 { invariant 0 <= i && i <= n; decreases n - i }
	loop 2 { invariant 0 <= i && i <= n; decreases n - i }
	loop 3 { invariant 0 <= j && j <= 3; decreases 3 - j }
}

func Ranges(xs, ys []int) int {
	borrows read(xs) && read(ys)
	loop 1 { invariant true }
	loop 2 { invariant true }
}

func one(x int) int { ensures result == 1 }
`

// Total correctness is a statement about runs, whatever the generated
// conditions say. These are small programs with a proof or a refutation of it.
func TestAnttModel(t *testing.T) {
	needsAntt(t)
	if ok, log := anttFile(t, "Model", ""); !ok {
		t.Fatal(log)
	}
}

// The model of goroutines has races. Two accesses that nothing orders are an
// error, also in a small program with a go statement and a store in both
// goroutines, and whatever permissions they claim to have.
func TestAnttRaces(t *testing.T) {
	needsAntt(t)
	if ok, log := anttFile(t, "Race", ""); !ok {
		t.Fatal(log)
	}
}

// The proof that the conditions imply total correctness uses no axiom.
func TestAnttSoundness(t *testing.T) {
	needsAntt(t)
	c := &checker{}
	defer c.closeAntt()
	p := c.openAntt(t.TempDir())
	p.list()
	// Sound is about sequential functions, the others are about goroutines.
	for _, module := range []string{"Sound", "Goroutine", "Thread", "Schedule", "Together", "Link"} {
		ok, log := p.run(p.path("GV", module))
		if !ok || strings.Contains(log, "axiom") {
			t.Errorf("%s: %s", module, log)
		}
	}
}

func TestAnttPolicy(t *testing.T) {
	needsAntt(t)
	dir := fixture(t, "first")
	path := filepath.Join(dir, "proofs", "First.antt")
	good := contents(t, path)
	head := "from goverify.GV.Sound use Conditions\nuse goverify.Generated.examples_first_First as G\n"
	for _, tc := range []struct{ name, text, msg string }{
		{"axiom", head + "\naxiom cheat : Conditions G.program\n\npub conditions : Conditions G.program\nconditions = cheat\n", "cheat"},
		{"hole", head + "\npub conditions : Conditions G.program\nconditions = ?later\n", "?later"},
		{"indirect hole", head + "\nhidden : Conditions G.program\nhidden = ?later\n\npub conditions : Conditions G.program\nconditions = hidden\n", "?later"},
		{"weaker", head + "\npub conditions : Type 1\nconditions = Type 0\n", "audited"},
		{"missing", head, "conditions"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			write(path, tc.text)
			d := anttAlone(t, dir, "First")
			if d.status != unproved || !strings.Contains(d.text, tc.msg) {
				t.Errorf("%s: %s", statusName(d.status), d.text)
			}
		})
	}
	// Excluded middle is allowed and disclosed.
	write(path, "from Prim.Axiom use lem\n"+strings.ReplaceAll(good, "conditions ", "direct ")+`
both : ((P : Type 0) → IsProp P → Dec P) × Conditions G.program
both = (λ P h. lem P h, direct)

pub conditions : Conditions G.program
conditions = both.1
`)
	log := projectOutput(t, verified, "check", "--func", "First", dir)
	containsAll(t, log, "verified=1", "First.antt uses excluded middle", "antt with its native numbers")
}

// A caller counts only with every function that it calls, including the chain
// Reset → Collect → Push. A broken dependency invalidates its caller even if
// the caller's own proof is still cached.
func TestDependencies(t *testing.T) {
	needsAntt(t)
	dir := fixture(t, "ownership")
	projectOutput(t, verified, "generate", dir)
	log := projectOutput(t, verified, "check", "--verbose", dir)
	containsAll(t, log, "verified=8", trust)
	edit(t, filepath.Join(dir, "proofs", "Collect.antt"), "conditions w", "conditions v")
	expect(t, unproved, "dependency Collect", func() { run([]string{"check", "--func", "Reset", dir}) })
	edit(t, filepath.Join(dir, "proofs", "SetFirst.antt"), "conditions w", "conditions v")
	expect(t, unproved, "dependency SetFirst", func() { run([]string{"check", "--func", "ReadThenWrite", dir}) })
}

// Without antt, generation works and a check fails. It never counts a proof.
func TestWithoutAntt(t *testing.T) {
	t.Setenv("ANTT_HOME", "")
	dir := fixture(t, "first")
	projectOutput(t, verified, "generate", "--func", "First", dir)
	module := editorProject(moduleRoot(dir)).path("Generated", "examples_first_First")
	containsAll(t, contents(t, module), "W.get (W.mem_bits {n = 64}) now")
	for _, command := range []string{"check", "prove"} {
		expect(t, failure, "set ANTT_HOME", func() { run([]string{command, "--func", "First", dir}) })
	}
}

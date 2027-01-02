package main

import (
	"path/filepath"
	"strings"
	"testing"
)

func mutexFixture(t *testing.T, body, spec string) string {
	dir := t.TempDir()
	write(filepath.Join(dir, "p.go"), "package p\n\nimport \"sync\"\n\ntype A struct {\n\tid int\n\tmu sync.Mutex\n\tn int\n}\n\n"+body+"\n")
	write(filepath.Join(dir, "p.goverify"), "package p\n\nimport \"sync\"\n\n"+spec+"\n")
	return dir
}

const (
	accountMutex = "type A struct { mu protects write(&n) && n >= 0 }\n"
	guardsMutex  = "contract G(x *int) for sync.Mutex { protects write(x) }\n"
	useAccount   = "func F(a *A) { requires shared(&a.mu) waits a.mu }"
)

func TestMutexErrors(t *testing.T) {
	const lock = "func F(a *A) { a.mu.Lock(); a.n++; a.mu.Unlock() }"
	const add = "func Add(m *sync.Mutex, x *int) { m.Lock(); *x++; m.Unlock() }\n"
	const addSpec = "func Add(m *sync.Mutex, x *int) { requires m is G(x) && x != nil waits m }\n"
	const variables = "var m sync.Mutex\nvar n int\n"
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"field", lock, accountMutex + useAccount, verified, ""},
		{"defer", "func F(a *A) { a.mu.Lock(); defer a.mu.Unlock(); a.n++ }", accountMutex + useAccount, verified, ""},
		{"contract of a parameter", add, guardsMutex + addSpec, verified, ""},
		{"package variable", variables + "func F() { m.Lock(); n++; m.Unlock() }", "package { m protects write(&n) ensures shared(&m) }\nfunc F() { requires shared(&m) waits m }", verified, ""},
		{"go", add + "func F() { var m sync.Mutex; x := 0; go Add(&m, &x) }", guardsMutex + addSpec + "func F() {}", verified, ""},
		{"go with a literal", "func F() { x := 0; go func() { x++ }() }", "func F() { func 1() { borrows write(&x) } }", verified, ""},
		{"go in a loop", add + "func F() { var m sync.Mutex; x := 0; for range 3 { go Add(&m, &x) } }", guardsMutex + addSpec + "func F() { loop { invariant true } }", verified, ""},
		{"lock that the caller holds", "func F(a *A) { a.n++; a.mu.Unlock() }", accountMutex + "func F(a *A) { requires held(&a.mu) && write(&a.n) && a.n >= 0 }", verified, ""},
		{"shared on return", "func F() *A { return &A{} }", accountMutex + "func F() *A { ensures shared(&result.mu) }", verified, ""},
		{"order", lock, "type A struct { mu protects write(&n) mu ordered by id + 1 }\n" + useAccount, verified, ""},

		{"definitions of the same names", "func F(a *A) int { return a.n }", "def shared(n int) bool { return n > 0 }\ndef held(n int) int { return n }\nfunc F(a *A) int { borrows read(a) requires a != nil && shared(a.n) ensures result == held(a.n) }", verified, ""},
		{"own definition of shared", lock, accountMutex + "def shared(m *sync.Mutex) bool { return m != nil }\n" + useAccount, unsupported, ""},
		{"without a declaration", lock, useAccount, invalid, "missing a declaration of what the mutex protects"},
		{"without protects", lock, "type A struct { mu ordered by id }\n" + useAccount, invalid, "A.mu needs a protects clause"},
		{"declared twice", lock, accountMutex + "type A struct { mu protects write(&n) mu ordered by id mu ordered by id }\n" + useAccount, invalid, "duplicate order of A.mu"},
		{"no such field", lock, "type A struct { lock protects write(&n) }\n" + useAccount, invalid, "A has no field lock"},
		{"no such type", lock, "type C struct { mu protects write(&n) }\n" + useAccount, invalid, "no matching Go type C"},
		{"field that is no mutex", lock, "type A struct { id protects write(&n) }\n" + useAccount, unsupported, "only a sync.Mutex can protect something"},
		{"order that can change", lock, "type A struct { mu protects write(&n) mu ordered by n }\n" + useAccount, invalid, "n orders A.mu, so it can never change"},
		{"mutex that protects a mutex", "type N struct { mu sync.Mutex; next *N }\nfunc F(x *N) { x.mu.Lock(); x.mu.Unlock() }", "type N struct { mu protects write(&next) && shared(&next.mu) }\nfunc F(x *N) { requires shared(&x.mu) }", unsupported, "can't say something about a mutex"},
		{"parameter without a contract", add, guardsMutex + "func Add(m *sync.Mutex, x *int) { requires shared(m) waits m }", invalid, "declare contract C(...) for sync.Mutex"},
		{"parameter with too few arguments", add, guardsMutex + "func Add(m *sync.Mutex, x *int) { requires m is G() waits m }", invalid, "G has 1 parameters"},
		{"contract with parameters for another type", add, "contract G(x *int) for A { }\n" + addSpec, unsupported, "can only be for sync.Mutex"},
		{"lock of an unknown mutex", add, guardsMutex + "func Add(m *sync.Mutex, x *int) { borrows write(x) }", unsupported, "no contract says what this mutex protects"},
		{"held under or", lock, accountMutex + "func F(a *A) { requires shared(&a.mu) ensures held(&a.mu) || true waits a.mu }", unsupported, "held(...) can only stand on its own"},
		{"held as a borrow", lock, accountMutex + "func F(a *A) { borrows held(&a.mu) waits a.mu }", invalid, "write requires held(...)"},
		{"waits for no mutex", lock, accountMutex + "func F(a *A) { requires shared(&a.mu) waits a.n }", invalid, "expected a sync.Mutex"},

		{"pointer in a variable", "var m = &sync.Mutex{}\nfunc F() { m.Lock(); m.Unlock() }", guardsMutex + "func F() { borrows read(&m) waits any }", unsupported, "a mutex behind a pointer in a package variable"},
		{"pointer in a field", "type B struct { m *sync.Mutex }\nfunc F(b *B) { b.m.Lock() }", guardsMutex + "func F(b *B) { borrows read(b) requires b != nil }", unsupported, "a mutex behind a pointer"},
		{"TryLock", "func F(a *A) { if a.mu.TryLock() { a.mu.Unlock() } }", accountMutex + useAccount, unsupported, "TryLock"},
		{"Lock as a value", "func F(a *A) { f := a.mu.Lock; f() }", accountMutex + useAccount, unsupported, ""},
		{"Lock through an interface", "func F(l sync.Locker) { l.Lock() }", "func F(l sync.Locker) {}", unsupported, ""},
		{"defer Lock", "func F(a *A) { a.mu.Lock(); a.mu.Unlock(); defer a.mu.Lock() }", accountMutex + useAccount, unsupported, "defer with a method of sync.Mutex other than Unlock"},
		{"go Unlock", "func F(a *A) { a.mu.Lock(); go a.mu.Unlock() }", accountMutex + useAccount, unsupported, "a goroutine that only locks or unlocks a mutex"},
		{"go with a function that keeps a lock", "func G(a *A) { a.mu.Lock() }\nfunc F(a *A) { go G(a) }", accountMutex + "func G(a *A) { requires shared(&a.mu) ensures held(&a.mu) waits a.mu }\nfunc F(a *A) { requires shared(&a.mu) }", unsupported, "nobody would unlock it"},
		{"go with a library function", "func F() { go println() }", "func F() {}", unsupported, ""},
		{"copy of a struct with a mutex", "func F(a *A) int { b := *a; return b.n }", accountMutex + "func F(a *A) int { borrows read(a) requires a != nil }", verified, ""},
		// Nobody has a permission for a shared mutex, so a proof can only copy one
		// that nobody locks.
		{"copy of a mutex", "func F(a *A) { m := a.mu; m.Lock() }", accountMutex + useAccount, unsupported, "no contract says what this mutex protects"},
		{"assignment to a struct with a mutex", "func F(a *A) { *a = A{} }", accountMutex + "func F(a *A) { borrows write(a) requires a != nil }", verified, ""},
		{"struct with a mutex as a parameter", "func F(a A) {}", accountMutex + "func F(a A) {}", verified, ""},
		{"comparison of mutexes", "func F(a, b *sync.Mutex) bool { return *a == *b }", "func F(a, b *sync.Mutex) bool { borrows read(a) && read(b) requires a != nil && b != nil }", unsupported, "expected comparable value data"},
		{"comparison of structs with a mutex", "func F(a, b *A) bool { return *a == *b }", accountMutex + "func F(a, b *A) bool { borrows read(a) && read(b) requires a != nil && b != nil }", unsupported, "expected comparable value data"},
		{"RWMutex", "func F(m *sync.RWMutex) { m.Lock(); m.Unlock() }", "func F(m *sync.RWMutex) {}", unsupported, ""},
		{"WaitGroup", "func F() { var w sync.WaitGroup; w.Wait() }", "func F() {}", verified, ""},
		{"WaitGroup in a block", "func F(b bool) { if b { var w sync.WaitGroup; w.Wait() } }", "func F(b bool) {}", unsupported, "a sync.WaitGroup in a block"},
		{"second WaitGroup", "func F() { var v, w sync.WaitGroup; v.Wait(); w.Wait() }", "func F() {}", unsupported, "a second sync.WaitGroup in the same function"},
		{"WaitGroup as an argument", "func G(w *sync.WaitGroup) {}\nfunc F() { var w sync.WaitGroup; G(&w) }", "func G(w *sync.WaitGroup) {}\nfunc F() {}", unsupported, "other than a call of its methods"},
		{"WaitGroup of the caller", "func F(w *sync.WaitGroup) { w.Wait() }", "func F(w *sync.WaitGroup) {}", unsupported, "isn't a local variable of this function"},
		{"WaitGroup in a field", "type B struct { w sync.WaitGroup }\nfunc F() B { return B{} }", "func F() B {}", unsupported, "a sync.WaitGroup in a field"},
		{"defer Wait", "func F() { var w sync.WaitGroup; defer w.Wait() }", "func F() {}", verified, ""},
		{"defer Go", "func F() { var w sync.WaitGroup; defer w.Go(func() {}) }", "func F() { func 1() {} }", unsupported, "defer with the method Go"},
		{"Add, go and Done", "func W(w *sync.WaitGroup) { defer w.Done() }\nfunc F() { var w sync.WaitGroup; w.Add(1); go W(&w); w.Wait() }", "func W(w *sync.WaitGroup) { requires completion(w, true) }\nfunc F() {}", verified, ""},
		{"pointer to a WaitGroup", "func W(w *sync.WaitGroup) { defer w.Done() }\nfunc F() { w := new(sync.WaitGroup); w.Add(1); go W(w); w.Wait() }", "func W(w *sync.WaitGroup) { requires completion(w, true) }\nfunc F() {}", verified, ""},
		{"Done in a literal", "func F() { var w sync.WaitGroup; w.Add(1); go func() { w.Done() }(); w.Wait() }", "func F() { func 1() { requires completion(&w, true) } }", verified, ""},
		{"Done in a method", "func (a *A) W(w *sync.WaitGroup) { defer w.Done() }\nfunc F(a *A) { var w sync.WaitGroup; w.Add(1); go a.W(&w); w.Wait() }", "func (a *A) W(w *sync.WaitGroup) { requires completion(w, true) }\nfunc F(a *A) {}", verified, ""},
		{"completion under &&", "func F() { var w sync.WaitGroup; w.Add(1); x := 1; go func(y int) { w.Done() }(x); w.Wait() }", "func F() { func 1(y int) { requires y > 0 && (completion(&w, y > 0) && y < 9) } }", verified, ""},
		{"own definition of completion", "func F() {}", "def completion(n int) bool { return n > 0 }\nfunc F() { requires completion(1) }", verified, ""},
		{"Done without completion", "func W(w *sync.WaitGroup) { w.Done() }", "func W(w *sync.WaitGroup) {}", invalid, "its contract has to say what holds then: requires completion(w, ...)"},
		{"completion without Done", "func W(w *sync.WaitGroup) {}", "func W(w *sync.WaitGroup) { requires completion(w, true) }", invalid, "never calls wg.Done"},
		{"completion of another variable", "func W(w *sync.WaitGroup) { defer w.Done() }\n", "func W(w *sync.WaitGroup) { requires completion(&w, true) }", invalid, "completion(w, ...)"},
		{"completion and ensures", "func W(w *sync.WaitGroup) { defer w.Done() }\n", "func W(w *sync.WaitGroup) { requires completion(w, true) ensures true }", invalid, "ensures and completion in the same contract"},
		{"completion under ||", "func W(w *sync.WaitGroup) { defer w.Done() }\n", "func W(w *sync.WaitGroup) { requires completion(w, true) || true }", invalid, "completion can only stand in a requires clause"},
		{"two completions", "func W(w *sync.WaitGroup) { defer w.Done() }\n", "func W(w *sync.WaitGroup) { requires completion(w, true) && completion(w, true) }", invalid, "a second completion clause"},
		{"step after Done", "func W(w *sync.WaitGroup, x *int) { w.Done(); *x = 1 }", "func W(w *sync.WaitGroup, x *int) { borrows write(x) requires x != nil && completion(w, true) }", unsupported, "might not be the last step"},
		{"return before Done", "func W(w *sync.WaitGroup, b bool) { if b { return }; w.Done() }", "func W(w *sync.WaitGroup, b bool) { requires completion(w, true) }", unsupported, "might not be the last step"},
		{"return before defer Done", "func W(w *sync.WaitGroup, b bool) { if b { return }; defer w.Done() }", "func W(w *sync.WaitGroup, b bool) { requires completion(w, true) }", unsupported, "might not be the last step"},
		{"deferred call after Done", "func G() {}\nfunc W(w *sync.WaitGroup) { defer G(); defer w.Done() }", "func G() {}\nfunc W(w *sync.WaitGroup) { requires completion(w, true) }", unsupported, "might not be the last step"},
		{"Done on one path", "func W(w *sync.WaitGroup, b bool) { if b { w.Done() } }", "func W(w *sync.WaitGroup, b bool) { requires completion(w, true) }", unsupported, "might not be the last step"},
		{"Done twice", "func W(w *sync.WaitGroup) { defer w.Done(); w.Done() }", "func W(w *sync.WaitGroup) { requires completion(w, true) }", unsupported, "might not be the last step"},
		{"Done by the function that waits", "func F() { var w sync.WaitGroup; w.Add(1); w.Done(); w.Wait() }", "func F() {}", unsupported, "A goroutine that it starts has to call it"},
		{"call of a function with Done", "func W(w *sync.WaitGroup) { defer w.Done() }\nfunc F() { var w sync.WaitGroup; w.Add(1); W(&w); w.Wait() }", "func W(w *sync.WaitGroup) { requires completion(w, true) }\nfunc F() {}", unsupported, "other than a call of its methods"},
		{"call of a literal with Done", "func F() { var w sync.WaitGroup; w.Add(1); func() { w.Done() }(); w.Wait() }", "func F() { func 1() { requires completion(&w, true) } }", unsupported, "Start it with go"},
		{"Go with a literal that calls Done", "func F() { var w sync.WaitGroup; w.Go(func() { w.Done() }); w.Wait() }", "func F() { func 1() { requires completion(&w, true) } }", unsupported, "Start it with go"},
		{"Done in an argument of go", "func G(n int) {}\nfunc F() { var w sync.WaitGroup; w.Add(1); go G(func() int { defer w.Done(); return 1 }()); w.Wait() }", "func G(n int) {}\nfunc F() { func 1() int { requires completion(&w, true) } }", unsupported, "Start it with go"},
		{"Add in the goroutine", "func F() { var w sync.WaitGroup; go func() { w.Add(1); w.Done() }(); w.Wait() }", "func F() { func 1() { requires completion(&w, true) } }", unsupported, "isn't a local variable of this function"},
		{"WaitGroup that the goroutine passes on", "func W(w *sync.WaitGroup) { defer w.Done() }\nfunc V(w *sync.WaitGroup) { go W(w) }", "func W(w *sync.WaitGroup) { requires completion(w, true) }\nfunc V(w *sync.WaitGroup) {}", unsupported, "isn't a local variable of this function"},
		{"copy of a pointer to a WaitGroup", "func F() { w := &sync.WaitGroup{}; v := w; v.Wait() }", "func F() {}", unsupported, "other than a call of its methods"},
		{"WaitGroup in a contract", "func W(w *sync.WaitGroup) { defer w.Done() }", "func W(w *sync.WaitGroup) { requires w != nil && completion(w, true) }", invalid, "can only stand in completion"},
		{"credits without Add", "func F() { var w sync.WaitGroup; for range 3 { w.Go(func() {}) }; w.Wait() }", "func F() { loop { invariant credits(&w) == 0 } func 1() {} }", invalid, "never calls w.Add"},
		{"recursion that locks", "func F(a *A, n int) { if n > 0 { F(a, n-1) }; a.mu.Lock(); a.mu.Unlock() }", accountMutex + "func F(a *A, n int) { requires shared(&a.mu) waits a.mu decreases n }", unsupported, ""},
		{"init that locks", variables + "func init() { m.Lock(); m.Unlock() }", "package { m protects write(&n) ensures shared(&m) }\nfunc init() { requires shared(&m) waits m }", verified, ""},
		{"method behind an interface", "type I interface { Do() }\nfunc (a *A) Do() { a.mu.Lock(); a.mu.Unlock() }\nfunc F(i I) { i.Do() }",
			accountMutex + "contract C for I { func Do() { } }\nfunc F(i I) { requires i is C }\nfunc (a *A) Do() { requires shared(&a.mu) waits a.mu }\nimplement C for (a *A) { }", unsupported, "other goroutines"},
		{"function value", "func F() func() { var m sync.Mutex; return func() { m.Lock(); m.Unlock() } }",
			"contract C for func() { func () { } }\nfunc F() func() { ensures result is C func 1() { implement C { } } }", unsupported, ""},
		{"go in a function value", "func G() {}\nfunc F() func() { return func() { go G() } }",
			"contract C for func() { func () { } }\nfunc G() {}\nfunc F() func() { ensures result is C func 1() { implement C { } } }", unsupported, "other goroutines"},
		{"go with a function value", "func F(f func()) { go f() }", "contract C for func() { func () { } }\nfunc F(f func()) { requires f is C }", verified, ""},
		{"go with a method", "func (a *A) Do() {}\nfunc F(a *A) { go a.Do() }", "func (a *A) Do() {}\nfunc F(a *A) {}", verified, ""},
		{"recursion through go", "func F(n int) { go F(n) }", "func F(n int) { }", unsupported, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, tc.status, tc.issue, func() {
				src := load(mutexFixture(t, tc.body, tc.spec), "")
				translateAll(src)
				if src.packageStart() != nil {
					src.translate(startKey)
				}
			})
		})
	}
}

// Testing runs a function that has a mutex of its own. It can't make one that
// other goroutines already use.
func TestMutexSamples(t *testing.T) {
	dir := fixture(t, filepath.Join("mutexes", "counter"))
	expect(t, unsupported, "can't set up a mutex that other goroutines use", func() { run([]string{"test", "--func", "Increase", dir}) })
	tasks := fixture(t, filepath.Join("tasks", "workers"))
	expect(t, unsupported, "calls Done of a sync.WaitGroup", func() { run([]string{"test", "--func", "set", tasks}) })
	expect(t, verified, "", func() { run([]string{"test", "--func", "Twice", dir}) })
}

// Each program keeps the rules for mutexes. Its saved proof must fail for a
// neighbor that breaks one of them.
func TestMutexProofs(t *testing.T) {
	needsAntt(t)
	const ordered = "type A struct { mu protects write(&n) mu ordered by id }\n"
	const add = "func Add(m *sync.Mutex, x *int) { m.Lock(); *x++; m.Unlock() }\n"
	const addSpec = "func Add(m *sync.Mutex, x *int) { requires m is G(x) waits m }\n"
	const guards = "contract G(x *int) for sync.Mutex { protects write(x) && x != nil }\n"
	const variable = "var m sync.Mutex\nvar n int\n"
	const two = "func F(a, b *A) { requires shared(&a.mu) && shared(&b.mu) && "
	for _, tc := range []struct{ name, body, spec, before, after string }{
		{"missing unlock", "func F(a *A) { a.mu.Lock(); a.n++; a.mu.Unlock() }", ordered + useAccount, "a.n++; a.mu.Unlock()", "a.n++"},
		{"missing unlock on a path", "func F(a *A) { a.mu.Lock(); if a.n == 3 { a.mu.Unlock(); return }; a.mu.Unlock() }", ordered + useAccount, "a.mu.Unlock(); return", "return"},
		{"double lock", "func F(a *A) { a.mu.Lock(); a.mu.Unlock(); a.mu.Lock(); a.mu.Unlock() }", ordered + useAccount, "a.mu.Lock(); a.mu.Unlock(); a.mu.Lock(); a.mu.Unlock()", "a.mu.Lock(); a.mu.Lock(); a.mu.Unlock(); a.mu.Unlock()"},
		{"double unlock", "func F(a *A) { a.mu.Lock(); a.mu.Unlock() }", ordered + useAccount, "a.mu.Unlock()", "a.mu.Unlock(); a.mu.Unlock()"},
		{"lock in the wrong order", "func F(a, b *A) { a.mu.Lock(); b.mu.Lock(); b.mu.Unlock(); a.mu.Unlock() }", ordered + two + "a.id < b.id waits a.mu, b.mu }", "a.mu.Lock(); b.mu.Lock()", "b.mu.Lock(); a.mu.Lock()"},
		{"lock that may be the same", "func F(a, b *A) { a.mu.Lock(); b.mu.Lock(); b.mu.Unlock(); a.mu.Unlock() }", ordered + two + "a.id < b.id waits a.mu, b.mu }", "a.id < b.id", "a.id <= b.id"},
		{"read without the lock", "func F(a *A) int { a.mu.Lock(); n := a.n; a.mu.Unlock(); return n }", ordered + "func F(a *A) int { requires shared(&a.mu) waits a.mu }", "n := a.n; a.mu.Unlock()", "a.mu.Unlock(); n := a.n"},
		{"broken invariant", "func F(a *A) { a.mu.Lock(); a.n = 0; a.mu.Unlock() }", accountMutex + useAccount, "a.n = 0", "a.n = -1"},
		{"value from before the lock", "func F(a *A) bool { a.mu.Lock(); x := a.n; y := a.n; a.mu.Unlock(); return x == y }", ordered + "func F(a *A) bool { requires shared(&a.mu) ensures result waits a.mu }", "x := a.n; y", "x := a.n; a.mu.Unlock(); a.mu.Lock(); y"},
		{"no right to wait", "func F(a *A) { a.mu.Lock(); a.mu.Unlock() }", ordered + useAccount, " waits a.mu", ""},
		{"call while it holds the lock", "func G(a *A) { a.mu.Lock(); a.mu.Unlock() }\nfunc F(a *A) { a.mu.Lock(); a.mu.Unlock(); G(a) }",
			ordered + "func G(a *A) { requires shared(&a.mu) waits a.mu }\n" + useAccount, "a.mu.Lock(); a.mu.Unlock(); G(a)", "a.mu.Lock(); G(a); a.mu.Unlock()"},
		{"unlock for the caller", "func F(a *A) { a.n = 1; a.mu.Unlock() }", ordered + "func F(a *A) { requires held(&a.mu) && write(&a.n) }", "held(&a.mu) && write(&a.n)", "shared(&a.mu) && write(&a.n)"},
		{"lock for the caller", "func F(a *A) { a.mu.Lock() }", ordered + "func F(a *A) { requires shared(&a.mu) ensures held(&a.mu) && write(&a.n) waits a.mu }", "ensures held(&a.mu) && write(&a.n) ", ""},
		{"race after go", add + "func F() { x := 0; var m sync.Mutex; go Add(&m, &x) }", guards + addSpec + "func F() {}", "go Add(&m, &x)", "go Add(&m, &x); x++"},
		{"two goroutines without a lock", "func G(x *int) { *x = 1 }\nfunc F() { x := 0; go G(&x) }", "func G(x *int) { borrows write(x) requires x != nil }\nfunc F() {}", "go G(&x)", "go G(&x); go G(&x)"},
		{"goroutine without its precondition", "func G(n int) {}\nfunc F() { go G(1) }", "func G(n int) { requires n > 0 }\nfunc F() {}", "G(1)", "G(0)"},
		{"loop that unlocks", "func F(a *A) { for range 3 { a.mu.Lock(); a.mu.Unlock() } }", ordered + "func F(a *A) { requires shared(&a.mu) waits a.mu loop { invariant true } }", "a.mu.Lock(); a.mu.Unlock()", "a.mu.Lock()"},
		{"loop while it holds the lock", "func F(a *A) { a.mu.Lock(); for range 3 { a.n++ }; a.mu.Unlock() }", ordered + "func F(a *A) { requires shared(&a.mu) waits a.mu loop { invariant a != nil && write(&a.n) } }", " && write(&a.n)", ""},
		{"measure of a loop that waits", "func F(a *A) { for i := 0; i < 3; i++ { a.mu.Lock(); a.mu.Unlock() } }", ordered + "func F(a *A) { requires shared(&a.mu) waits a.mu loop { invariant 0 <= i && i <= 3 decreases 3 - i } }", "decreases 3 - i", "decreases 3"},
		{"new object", "func F() *A { return &A{} }", ordered[:strings.Index(ordered, " mu ordered")] + " }\nfunc F() *A { ensures shared(&result.mu) }", "&A{}", "nil"},
		{"contract of a mutex without a lock", "func G(n int) int { return n }\nfunc F(a *A) int { return G(1) }", ordered + "func G(n int) int { ensures result == n }\nfunc F(a *A) int { requires shared(&a.mu) ensures result == 1 && shared(&a.mu) }", "G(1)", "G(2)"},
		{"call and go", "func G(n int) int { return n }\nfunc F() int { go G(1); return G(2) }", "func G(n int) int { requires n > 0 ensures result == n }\nfunc F() int { ensures result == 2 }", "go G(1)", "go G(0)"},
		{"package variable", variable + "func F() { m.Lock(); n++; m.Unlock() }", "package { m protects write(&n) ensures shared(&m) }\nfunc F() { requires shared(&m) waits m }", "n++; m.Unlock()", "m.Unlock(); n++"},
		{"function value", "func F(f func()) { go f() }", "contract C for func() { func () { requires true } }\nfunc F(f func()) { requires f is C }", "func () { requires true", "func () { requires false"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			good, all := tc.body+"\x00"+tc.spec, strings.Replace(tc.body+"\x00"+tc.spec, tc.before, tc.after, 1)
			if good == all {
				t.Fatalf("missing text %q", tc.before)
			}
			body, spec, _ := strings.Cut(all, "\x00")
			proof := proveSaved(t, load(mutexFixture(t, tc.body, tc.spec), ""), "F")
			refuse(t, load(mutexFixture(t, body, spec), ""), "F", proof)
		})
	}
}

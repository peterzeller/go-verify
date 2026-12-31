// Ported from the Gobra test regressions/features/atomicsAndInvariants/spinlock.gobra.

package spinlock

// Function signature taken from https://pkg.go.dev/sync/atomic#CompareAndSwapInt32.
func CompareAndSwapInt32(addr *int32, oldv int32, newv int32) (swapped bool) {
	panic("abstract: the Gobra test assumes this contract")
}

// gobra-diff[code]: Gobra has `ghost inv pred()` and `ghost locked gpointer[bool]`; the ghost field locked is an ordinary field.
type SLock struct {
	state  *int32
	locked *bool
}

// gobra-diff[code]: Gobra declares `func Alloc(ghost inv pred()) (m SLock)`.
// gobra-diff[code]: the last `return` is added, because Go requires it.
func Alloc() (m SLock) {
	m.state = new(int32)
	m.locked = new(bool)
	assert(*m.state == 0 || *m.state == 1)
	assert(!(*m.state == 0) || !*m.locked)
	assert(!(*m.state == 1) || *m.locked)
	return
}

func (m SLock) Lock() {
	locked := false
	for !locked {
		locked = CompareAndSwapInt32(m.state, 0, 1)
		if locked {
			*m.locked = true
			assert(*m.locked)
		}
		assert(*m.state == 0 || *m.state == 1)
		assert(!(*m.state == 0) || !*m.locked)
		assert(!(*m.state == 1) || *m.locked)
	}
}

func (m SLock) Unlock() {
	CompareAndSwapInt32(m.state, 1, 0)
	*m.locked = false
	assert(*m.state == 0 || *m.state == 1)
	assert(!(*m.state == 0) || !*m.locked)
	assert(!(*m.state == 1) || *m.locked)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

// Ported from the Gobra test regressions/features/adts/stateMachine1.gobra.

package adts

type Machine struct {
	current int
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func (m *Machine) transitionProcessorSignal(signal int) (res *Machine, addtionalSignal int) {
	addtionalSignal = -1
	if m.current == 0 {
		if signal == 0 {
			m.current = 1
			addtionalSignal = 0
		} else {
			m.current = 2
			addtionalSignal = 1
		}
	} else if m.current == 2 {
		m.current = 2
	} else {
		if signal == 1 {
			m.current = 2
			addtionalSignal = 2
		} else {
			m.current = 1
		}
	}
	res = m
	assert(res.current >= 0)
	assert(res.current < 3)
	return
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func (m *Machine) transitionBusSignal(signal int) (res *Machine, flushed bool) {
	flushed = false
	if m.current == 0 {
		m.current = 0
	} else if m.current == 1 {
		if signal == 1 || signal == 2 {
			m.current = 0
		} else {
			m.current = 1
		}
	} else {
		flushed = true
		if signal == 0 {
			m.current = 1
		} else if signal == 1 {
			m.current = 0
		}
	}
	res = m
	assert(res.current >= 0)
	assert(res.current < 3)
	return
}

func client() {
	p1 := &Machine{0}
	p2 := &Machine{0}
	assert(p1.current >= 0)
	assert(p1.current < 3)
	assert(p2.current >= 0)
	assert(p2.current < 3)
	var addtionalSignal int
	var flushed bool
	p1, addtionalSignal = p1.transitionProcessorSignal(0)
	if addtionalSignal != -1 {
		p2, flushed = p2.transitionBusSignal(addtionalSignal)
	}
	assert(!flushed)
	p2, addtionalSignal = p2.transitionProcessorSignal(0)
	if addtionalSignal != -1 {
		p1, flushed = p1.transitionBusSignal(addtionalSignal)
	}
	assert(!flushed)
	p1, addtionalSignal = p1.transitionProcessorSignal(1)
	if addtionalSignal != -1 {
		p2, flushed = p2.transitionBusSignal(addtionalSignal)
	}
	assert(!flushed)
	p2, addtionalSignal = p2.transitionProcessorSignal(1)
	if addtionalSignal != -1 {
		p1, flushed = p1.transitionBusSignal(addtionalSignal)
	}
	assert(flushed)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

// Ported from the Gobra test regressions/examples/switch.gobra.
// gobra-diff[reason]: Go rejects duplicate constant cases, so the repeated cases compare with a variable.

package pkg

func main() {
	res := absValSwitch(-1)
	assert(res == 1)
}

func absValSwitch(i int) (ret int) {
	// tests switch without statement and expression
	switch {
	case i < 0:
		ret = -1 * i
	case i > 0:
		ret = i
	default:
		ret = 0
	}
	return
}

// gobra-diff[code]: Gobra has `case 2:`.
func switchTest(i int) (ret int) {
	two := 2
	switch i {
	case 0, 1, 2:
		// test multiple expressions in case
		ret = 0
	case two:
		// tests order of case statements (this assignment should never be reached)
		ret = 1
	case 3:
		// tests single value
		ret = 2
	default:
		// tests default case
		ret = 3
	}
	return ret
}

func isOdd(i int) (ret bool) {
	// tests statement before expression in the switch statement
	switch i++; i % 2 {
	case 0:
		ret = true
	default:
		ret = false
	}
	return
}

func emptySwitch() {
	// tests that gobra can handle empty statements
	switch {
	}
}

func onlyDefault(i int) (ret int) {
	switch i {
	default:
		ret = 1
	}
	return ret
}

func testDefaultNotLast(i int) (ret int) {
	// tests support for default case not being the last one
	switch i {
	case 0:
		ret = 0
	default:
		ret = 1
	case 1:
		ret = 2
	}
	return
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
// gobra-diff[code]: Gobra has `case 0:`, `case 0:`, `case 0:`.
func testMultipleMatch(i int) (ret int) {
	zero := 0
	switch i {
	case 0:
		ret = 0
	case zero:
		ret = 1
	case zero:
		ret = 2
	case zero:
		ret = 3
	default:
		ret = 4
	}
	return
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

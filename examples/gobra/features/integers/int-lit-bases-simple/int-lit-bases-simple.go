// Ported from the Gobra test regressions/features/integers/int-lit-bases-simple.gobra.
// gobra-diff[reason]: Go limits untyped constants to 512 bits, so C1 is shortened to that size.

package integers

// untyped constants may have arbitrarily large values
const (
	C1 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF
)

func testHex() {
	assert(0xBadFace == 195951310)
	assert(0x2 == 2)
	assert(0xFF == 255)
}

func testBin() {
	assert(0b11 == 3)
	assert(0b1110 == 14)
	assert(int8(0b01111111) == 127)
	// 0b11010101 can be converted to uint8 but not to int8 (same behavior as the go compiler)
	assert(uint8(0b11010101) == 213)
}

func testOctal() {
	// integer literals starting with 0 are octal literals
	assert(017 == 15)
	assert(0o72 == 58)
	assert(0o37 == 31)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

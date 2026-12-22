// Ported from the Gobra test regressions/features/runes/rune_values.gobra.

package runes

func main() {
	assert('a' == 97)
	assert('ä' == 228)
	assert('本' == 26412)
	assert('\t' == 9)
	assert('\000' == 0)
	assert('\007' == 7)
	assert('\377' == 255)
	assert('\x07' == 7)
	assert('\xff' == 255)
	assert('\u12e4' == 4836)
	assert('\U00101234' == 1053236)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

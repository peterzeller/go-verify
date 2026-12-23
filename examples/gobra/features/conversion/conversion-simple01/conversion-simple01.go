// Ported from the Gobra test regressions/features/conversion/conversion-simple01.gobra.

package main

func to64(i int8) (res int64) {
	panic("abstract: the Gobra test assumes this contract")
}

func stringToByteSlConversion() {
	key := []byte("dummy key xxxxxx")
	assert(len(key) > 0)
}

func byteSlToStringConversion() {
	keyBytes := []byte{'a', 'b', 'c'}
	key := string(keyBytes)
	assert(0 < len(key))
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}

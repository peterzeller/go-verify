// Ported from the Gobra test regressions/features/strings/string-conv-simple1.gobra.

package strings

func TestSliceToString() {
	s := []byte{0, 1, 2}
	str := string(s)
	_ = str
}

func TestStringToSlice() {
	str := "hello world"
	s := []byte(str)
	_ = s
}

// non-effectful conversions can be used in function specification
func TestPureConversion(x uint8) (res uint16) {
	return uint16(x)
}

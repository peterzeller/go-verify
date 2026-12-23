// Ported from the Gobra test regressions/issues/000831.gobra.

package issue000883

// Converting a literal string to a []byte yields a slice with low length and low contents.
func test1() (res []byte) {
	res = []byte("test")
	return
}

// Converting a low string to a []byte yields a slice with low length and low contents.
func test2(s string) (res []byte) {
	res = []byte(s)
	return
}

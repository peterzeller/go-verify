// Ported from the Gobra test regressions/issues/001061.gobra.

package issue1061

// This test checks that `append` and `copy` specifications expose that the source
// slice/elements are not modified, even when full permissions are passed (since
// framing does not apply in that case).
func appendOne(s []string, v string) (result []string) {
	result = append(s, v)
	return
}

func myCopy(s []string) (result []string) {
	result = make([]string, len(s))
	copy(result, s)
	return
}

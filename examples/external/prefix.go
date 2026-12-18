// Package external demonstrates a file-local contract for an imported function.
package external

import "strings"

// PrefixLength returns the length of the matched prefix or zero.
func PrefixLength(text, prefix string) int {
	if strings.HasPrefix(text, prefix) {
		return len(prefix)
	}
	return 0
}

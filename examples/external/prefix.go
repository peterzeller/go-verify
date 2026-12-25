// Package external uses functions of the standard library through their shipped contracts.
package external

import "strings"

// PrefixLength returns the length of the matched prefix or zero.
func PrefixLength(text, prefix string) int {
	if strings.HasPrefix(text, prefix) {
		return len(prefix)
	}
	return 0
}

// FirstPart returns the text before the first comma. strings.Split returns a
// new slice, so the caller may read its elements.
func FirstPart(text string) string {
	parts := strings.Split(text, ",")
	return parts[0]
}

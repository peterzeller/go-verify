// Ported from the Gobra test regressions/issues/000705.gobra.

package issue000705

// adapted from Viper tutorial on magic wands
type ListEntry struct {
	next  *ListEntry
	value int
}

// gobra-diff[code]: `_ = index`, `_ = newIndex` are added, because Go rejects unused variables.
// gobra-diff[code]: Gobra has `newTmp, newIndex := l1.appendSubroutine(tmp, old(l1.Elems()))`.
func (l1 *ListEntry) append(l2 *ListEntry) {
	if l1.next == nil {
		l1.next = l2
	} else {
		tmp := l1.next
		index := 1
		_ = index
		newTmp, newIndex := l1.appendSubroutine(tmp)
		_ = newIndex
		newTmp.next = l2
	}
}

// gobra-diff[code]: `_ = prev` is added, because Go rejects unused variables.
func (l1 *ListEntry) appendSubroutine(tmp *ListEntry) (newTmp *ListEntry, newIndex int) {
	index := 1
	for tmp.next != nil {
		prev := tmp
		_ = prev
		tmp = tmp.next
		index = index + 1
	}
	newTmp = tmp
	newIndex = index
	return
}

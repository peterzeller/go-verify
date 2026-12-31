// Ported from the Gobra test regressions/features/globals/scion/monotonicset/bounded.gobra.

package monotonicset

// gobra-diff[code]: Gobra has the field `ghost valuesMap dict[uint16](gpointer[bool])`.
type BoundedMonotonicSet struct{}

func (b BoundedMonotonicSet) ContainsIsDup(i uint16) {
	assert(0 <= i)
	assert(i < 256)
	assert(0 <= i)
	assert(i < 256)
}

func (b BoundedMonotonicSet) DoesNotContainImpliesNotFContains(i uint16) {

}

func (b BoundedMonotonicSet) ContainsImpliesFContains(i uint16) {

}

func Alloc() (res BoundedMonotonicSet) {
	b := BoundedMonotonicSet{}
	var i uint16
	for i = 0; i < 256; i += 1 {

	}
	for i = 0; i < 256; i += 1 {
		assert(0 <= i)
		assert(i < 256)
	}
	return b
}

// gobra-diff[code]: Gobra has `ghost var ptr gpointer[bool] = b.valuesMap[v]`.
func (b BoundedMonotonicSet) Add(v uint16) {
	assert(0 <= v)
	assert(v < 256)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

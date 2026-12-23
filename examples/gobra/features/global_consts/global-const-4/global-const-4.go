// Ported from the Gobra test regressions/features/global_consts/global-const-4.gobra.

package pkg

const SimpleUntypedBoolConst = true

const SimpleTypedBoolConst bool = true

const BoolExprConst = SimpleUntypedBoolConst && SimpleTypedBoolConst

const DoesDeclOrderMatter bool = TypedIntConst < 43

const TypedIntConst int = 42

const (
	multiConst1     = 1
	multiConst2     = false
	multiConst3 int = 3
)

func client() {
	assert(DoesDeclOrderMatter)
	assert(BoolExprConst)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

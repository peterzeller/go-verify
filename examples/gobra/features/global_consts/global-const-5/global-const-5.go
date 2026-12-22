// Ported from the Gobra test regressions/features/global_consts/global-const-5.gobra.

package pkg

const PreConst = MiddleConst

const MiddleConst = 42

const PostConst = MiddleConst

func client() {
	assert(PreConst == MiddleConst)
	assert(MiddleConst == PostConst)
	assert(PostConst == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

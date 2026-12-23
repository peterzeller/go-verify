// Ported from the Gobra test regressions/features/channels/channel-fail9.go.

package pkg

func c() (res <-chan struct{}) {
	panic("abstract: the Gobra test assumes this contract")
}

func test1() {
	<-c()
}

type T interface {
	getC() (res <-chan struct{})
}

func test2(t T) {
	<-t.getC()
}

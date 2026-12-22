// Ported from the Gobra test regressions/features/channels/channel-simple2.gobra.

package pkg

// channel direction can implicitly be converted from Bi to Send or Recv:
func run(c chan int) {
	doSend(c)
	doRecv(c)
}

func doSend(sendChan chan<- int) {
	panic("abstract: the Gobra test assumes this contract")
}

func doRecv(recvChan <-chan int) {
	panic("abstract: the Gobra test assumes this contract")
}

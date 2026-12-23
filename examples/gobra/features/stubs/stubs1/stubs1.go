// Ported from the Gobra test regressions/features/stubs/stubs1.gobra.

package main

import "net"

func ipLen(ip net.IP) int {
	panic("abstract: the Gobra test assumes this contract")
}

func closePacketConn(conn net.PacketConn) error {
	return conn.Close()
}

func addrErrorTimeout(ae *net.AddrError) bool {
	b := !ae.Timeout()
	assert(b)
	return ae.Timeout()
}

func addrErrorTimeoutInterface(ae net.Error) bool {
	return ae.Timeout()
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}

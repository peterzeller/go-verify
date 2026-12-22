// Ported from the Gobra test regressions/issues/000341/pkg1/f1.gobra.

package pkg1

import "net"

type HostSVC uint16

var _ net.Addr = *new(HostSVC)

func (h HostSVC) String() string {
	panic("abstract: the Gobra test assumes this contract")
}

func (h HostSVC) Network() string {
	return ""
}

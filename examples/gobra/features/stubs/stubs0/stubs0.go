// Ported from the Gobra test regressions/features/stubs/stubs0.gobra.

package main

import "encoding/binary"
import "net"
import "strconv"
import "strings"
import "time"

// Checks that files from package "encoding/binary" are correctly parsed
func testEncodingBinary() {
	s := make([]byte, 2)
	binary.LittleEndian.PutUint16(s, uint16(0))
	res := binary.LittleEndian.String()
	assert(res == "LittleEndian")
}

// Checks that files from package "net" are correctly parsed
// 1: file net/ip.gobra
// gobra-diff[code]: `_ = s`, `_ = e` are added, because Go rejects unused variables.
func testNet1(ip net.IP) {
	s, e := ip.MarshalText()
	_ = s
	_ = e
}

// 2: file net/net.gobra
func testNet2(opErr *net.OpError) error {
	return opErr.Unwrap()
}

// Checks that files from package "strconv" are correctly parsed
// gobra-diff[code]: `_ = i` is added, because Go rejects unused variables.
func testStrconv() {
	i, _ := strconv.ParseUint("10", 10, 64)
	_ = i
}

// Checks that files from package "strings" are correctly parsed
func testStrings(s string) bool {
	return strings.HasPrefix(s, "test")
}

// Checks that files from package "time" are correctly parsed
// 1: file time/time.gobra
func testTime1(d time.Weekday) {
	res := d.String()
	assert(!(d == time.Wednesday) || res == "Wednesday")
}

// 2: file time/zoneinfo.gobra
func testTime2(name string) (res *time.Location) {
	return time.FixedZone(name, 0)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}

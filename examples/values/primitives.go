package example

func Enabled(active, disabled bool) bool { return active && !disabled }
func Join(a, b string) string            { return a + b }
func FirstByte(s string) byte            { return s[0] }
func IsASCII(r rune) bool                { return 0 <= r && r < 128 }

func Quotient(x, y int) int  { return x / y }
func Next8(x int8) int8      { return x + 1 }
func Negate16(x int16) int16 { return -x }
func Less32(x, y int32) bool { return x < y }
func Twice64(x int64) int64  { return x * 2 }

func Mask(x uint) uint         { return x & 255 }
func NextU8(x uint8) uint8     { return x + 1 }
func Invert16(x uint16) uint16 { return ^x }
func Smaller32(x, y uint32) uint32 {
	if x < y {
		return x
	}
	return y
}
func Mix64(x, y uint64) uint64           { return x ^ y }
func Offset(p uintptr, n uint32) uintptr { return p + uintptr(n) }

func Scale32(x, y float32) float32        { return x * y }
func Sum64(x, y float64) float64          { return x + y }
func Imaginary(z complex64) float32       { return imag(z) }
func MakeComplex(x, y float64) complex128 { return complex(x, y) }

// Ported from the Gobra test same_package/pkg_init/byte/byte.go.

package byte

type Byte struct {
	value byte
}

var byteCache [256]*Byte

func init() {
	for i := 0; i < 256; i++ {
		byteCache[i] = alloc(byte(i) - 128)
	}
}

func alloc(val byte) (res *Byte) {
	res = new(Byte)
	res.value = val
	return res
}

func (b *Byte) ByteValue() byte {
	return b.value
}

func ToVal(val byte) (res *Byte) {
	res = byteCache[val+128]
	return res
}

// Ported from the Gobra test same_package/pkg_init/names_sequential/names/name/name.go.
// gobra-diff[reason]: Go only lets other packages use exported names, so the fields _start and _length are called Start_ and Length_ here.

package name

type Name struct {
	Start_  int
	Length_ int
}

func init() {

}

// gobra-diff[code]: Gobra has `res._start = start`, `res._length = length`.
func New(start int, length int) (res *Name) {
	res = new(Name)
	res.Start_ = start
	res.Length_ = length
	return res
}

// gobra-diff[code]: Gobra has `return n._start`.
func (n *Name) start() int {
	return n.Start_
}

// gobra-diff[code]: Gobra has `return n._length`.
func (n *Name) length() int {
	return n.Length_
}

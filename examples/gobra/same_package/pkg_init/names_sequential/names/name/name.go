// Ported from the Gobra test same_package/pkg_init/names_sequential/names/name/name.go.
// Go only lets other packages use exported names, so the fields _start and _length are called Start_ and Length_ here.

package name

type Name struct {
	Start_  int
	Length_ int
}

func init() {

}

func New(start int, length int) (res *Name) {
	res = new(Name)
	res.Start_ = start
	res.Length_ = length
	return res
}

func (n *Name) start() int {
	return n.Start_
}

func (n *Name) length() int {
	return n.Length_
}

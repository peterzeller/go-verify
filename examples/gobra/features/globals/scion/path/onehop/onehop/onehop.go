// Ported from the Gobra test regressions/features/globals/scion/path/onehop/onehop.go.

package onehop

import "github.com/peterzeller/go-verify/examples/gobra/features/globals/scion/path"

const PathType path.Type = 2

func RegisterPath() {
	tmp := path.Metadata{Type: PathType, Desc: "OneHop"}
	path.RegisterPath(tmp)
}

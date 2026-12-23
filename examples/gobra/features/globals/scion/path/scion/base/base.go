// Ported from the Gobra test regressions/features/globals/scion/path/scion/base.go.

package scion

import "github.com/peterzeller/go-verify/examples/gobra/features/globals/scion/path"

const PathType path.Type = 1

func RegisterPath() {
	tmp := path.Metadata{Type: PathType, Desc: "SCION"}
	path.RegisterPath(tmp)
}

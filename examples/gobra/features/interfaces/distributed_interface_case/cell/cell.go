// Ported from the Gobra test regressions/features/interfaces/distributed_interface_case/cell/cell.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so cell is capitalized here.

package cell

type Cell struct {
	V int
}

// implementation of cell
func (c *Cell) GetVal() (res int) {
	return c.V
}

func (c *Cell) SetVal(v int) {
	c.V = v
}

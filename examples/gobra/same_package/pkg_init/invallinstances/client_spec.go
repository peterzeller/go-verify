// Ported from the Gobra test same_package/pkg_init/invallinstances/client_spec.gobra.

package invallinstances

func (c *Client) Id() int {
	return c.id
}

func TwoDiffInstancesHaveDiffIds(c1 *Client, c2 *Client) {
	assert(c1.id != c2.id)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

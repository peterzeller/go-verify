// Ported from the Gobra test regressions/issues/001063-1.gobra.

package issue1063_1

// Tests that ClientImpl.Ping has the same signature as Client.Ping.
type CallOption interface{}

type Client interface {
	Ping(req *int, opts ...CallOption) (*int, error)
}

type ClientImpl struct{}

func (c *ClientImpl) Ping(req *int, opts ...CallOption) (*int, error) {
	return req, nil
}

func New() Client {
	return &ClientImpl{}
}

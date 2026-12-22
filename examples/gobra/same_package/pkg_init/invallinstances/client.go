// Ported from the Gobra test same_package/pkg_init/invallinstances/client.go.

package invallinstances

// This example demonstrates the ability to have static invariants over all
// allocated instances of a type (using the New function), as originally demoed
// in Peter's paper (https://link.springer.com/chapter/10.1007/11526841_4)
// with the Client class. Interestingly, the proof annotations for the allocator
// (New) in this version and in the version from Peter are very similar even
// though one is based on ownership types and the other is based on SL/IDF.
var ids int

func init() {

}

type Client struct {
	id   int
	name string
}

func New(name string) (res *Client) {
	res = new(Client)
	res.name = name
	res.id = ids
	ids += 1
	return res
}

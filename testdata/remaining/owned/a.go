package a

type node struct {
	value int
	next  *node
}

func Next(p *node) *node { return p.next }

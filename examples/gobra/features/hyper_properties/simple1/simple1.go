// Ported from the Gobra test regressions/features/hyper_properties/simple1.gobra.

package mwe1

// //////////////////////////// Classification spec. //////////////////////////////
// cf. running-example/policy/classification.gobra
// cf. running-example/classifications/basic.gobra
type ClassificationSpec interface{}

func LowPost(sig ClassificationSpec) {
	panic("abstract: the Gobra test assumes this contract")
}

type DefaultClassification struct{}

// We express the IODSpec as a (IOD-)guarded transition system.
type IODSpec interface{}

// Our I/O spec. The state is the private key and the most recently received message.
type MWE1 struct{}

type state struct {
	key     int
	lastMsg int
}

// Receive message `m` over network.
func Recv() (m int) {
	panic("abstract: the Gobra test assumes this contract")
}

// Send tag `t` over network.
func Send(t int) {
	panic("abstract: the Gobra test assumes this contract")
}

func Declassify(t int) {
	panic("abstract: the Gobra test assumes this contract")
}

// Abstract function representing the computation of a MAC.
// key x message -> MAC tag
func MAC(arg1 int, arg2 int) int {
	panic("abstract: the Gobra test assumes this contract")
}

// Receives a message, authenticates it using a MAC, and sends the resulting tag.
// The state `s` contains the private key of this router,
// and the most recently received message.
// NOTE: it should suffice here to just require Reaches(...) after the program
// has terminated, bc. at the moment we definitely terminate and there is no way
// to violate the I/O spec. and "undo" this violation later on (-> safety property).
// TODO: in the future, we should probably check this after every I/O action instead?
// In the original example, I think this is done via the shared invariant.
func authenticate(s *state) {
	m := Recv()
	LowPost(DefaultClassification{})
	s.lastMsg = m
	t := MAC(s.key, m)
	Declassify(t)
	LowPost(DefaultClassification{})
	Send(t)
	LowPost(DefaultClassification{})
}

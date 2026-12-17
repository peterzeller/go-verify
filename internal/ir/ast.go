// Package ir models the typed input to the Lean verification library.
// Its four closed node families mirror GV.E, GV.MathE, GV.F and GV.Cmd.
// Only the printer knows their concrete Lean spelling.
package ir

import "math/big"

// Word expressions use Go's 32-bit arithmetic. A Slot identifies a resolved
// variable, never a source spelling. Slot zero holds the return value.
type Word interface{ word() }

type Lit uint32
type Slot uint
type Length struct{}
type Read struct{ Index Word }
type Add struct{ Left, Right Word }
type Sub struct{ Left, Right Word }
type Max struct{ Left, Right Word }

func (Lit) word()    {}
func (Slot) word()   {}
func (Length) word() {}
func (Read) word()   {}
func (Add) word()    {}
func (Sub) word()    {}
func (Max) word()    {}

// Math is unbounded. Signed is the only bridge from Word to Math.
type Math interface{ mathExpr() }

type Signed struct{ Value Word }
type Num struct{ Value *big.Int }
type Plus struct{ Left, Right Math }
type Minus struct{ Left, Right Math }

func (Signed) mathExpr() {}
func (Num) mathExpr()    {}
func (Plus) mathExpr()   {}
func (Minus) mathExpr()  {}

type Formula interface{ formula() }

type True struct{}
type Eq struct{ Left, Right Math }
type Lt struct{ Left, Right Math }
type Le struct{ Left, Right Math }
type And struct{ Left, Right Formula }
type Or struct{ Left, Right Formula }
type Implies struct{ Left, Right Formula }
type Not struct{ Body Formula }
type Forall struct {
	Binder Slot
	Count  Word
	Body   Formula
}
type Exists struct {
	Binder Slot
	Count  Word
	Body   Formula
}
type PredicateID uint
type ForallPred struct {
	Binder PredicateID
	Body   Formula
}
type Apply struct {
	Predicate PredicateID
	Arg       Word
}

func (True) formula()       {}
func (Eq) formula()         {}
func (Lt) formula()         {}
func (Le) formula()         {}
func (And) formula()        {}
func (Or) formula()         {}
func (Implies) formula()    {}
func (Not) formula()        {}
func (Forall) formula()     {}
func (Exists) formula()     {}
func (ForallPred) formula() {}
func (Apply) formula()      {}

type Cmd interface{ command() }

type Skip struct{}
type Set struct {
	Dst   Slot
	Value Word
}
type Return struct{ Value Word }
type Seq struct{ First, Next Cmd }
type Branch struct {
	Test       Formula
	Then, Else Cmd
}
type Loop struct {
	Test, Invariant Formula
	Measure         Math
	Body            Cmd
}
type Range struct {
	Index, Value Slot
	Invariant    Formula
	Body         Cmd
}
type Call struct {
	Dst      Slot
	Callee   uint
	Contract Contract
	A, B     Word
}

func (Skip) command()   {}
func (Set) command()    {}
func (Return) command() {}
func (Seq) command()    {}
func (Branch) command() {}
func (Loop) command()   {}
func (Range) command()  {}
func (Call) command()   {}

type Contract struct {
	Pre    Formula
	Borrow bool
	Post   Formula
}

type Program struct {
	Body     Cmd
	Contract Contract
	// Call.Callee indexes this slice in order of first use.
	Dependencies []Contract
}

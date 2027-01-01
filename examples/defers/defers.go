// Package defers shows deferred calls. They run when the function returns,
// last one first, with the arguments from the defer statement.
package defers

// An Account may only change while it is locked. The lock is a plain flag,
// since proofs are about sequential code.
type Account struct {
	locked  bool
	balance int
}

func (a *Account) lock() {
	if a.locked {
		panic("already locked")
	}
	a.locked = true
}

func (a *Account) unlock() {
	if !a.locked {
		panic("not locked")
	}
	a.locked = false
}

// Withdraw unlocks the account at both returns.
func (a *Account) Withdraw(amount int) bool {
	a.lock()
	defer a.unlock()
	if amount > a.balance {
		return false
	}
	a.balance -= amount
	return true
}

type Printer struct {
	indent int
	column int
}

func (p *Printer) restore(indent int) { p.indent = indent }

func (p *Printer) newline() { p.column = p.indent }

// Block prints with a larger indent and starts a new line at the end, which
// still has that indent. The first defer statement reads the old one.
func (p *Printer) Block(width int) {
	defer p.restore(p.indent)
	p.indent += 4
	defer p.newline()
	p.column += width
}

// Share changes its result after the return statement has set it.
func Share(part, total int) (percent int) {
	defer func() {
		if percent > 100 {
			percent = 100
		}
	}()
	if total == 0 {
		return 0
	}
	return part * 100 / total
}

// Print has a call to run only if stats is set.
func (p *Printer) Print(width int, stats *int) {
	if stats != nil {
		defer count(stats)
	}
	p.column += width
}

// Find runs the call also when it returns from inside the loop.
func Find(xs []int, x int, stats *int) int {
	defer count(stats)
	for i := range xs {
		if xs[i] == x {
			return i
		}
	}
	return -1
}

func count(n *int) { *n++ }

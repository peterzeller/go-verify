// Package account has bank accounts that several goroutines can use.
package account

import (
	"math"
	"sync"
)

// An Account has a balance that is never negative.
type Account struct {
	mu      sync.Mutex
	id      int
	balance int
}

// New opens an empty account. Each account needs an id of its own.
func New(id int) *Account {
	return &Account{id: id}
}

// Withdraw takes money if there is enough.
func (a *Account) Withdraw(amount int) bool {
	a.mu.Lock()
	defer a.mu.Unlock()
	if a.balance < amount {
		return false
	}
	a.balance -= amount
	return true
}

// Transfer moves money if there is enough, and locks the account with the
// smaller id first. Two transfers in opposite directions can't wait for each
// other.
func Transfer(from, to *Account, amount int) bool {
	first, second := from, to
	if to.id < from.id {
		first, second = to, from
	}
	first.mu.Lock()
	defer first.mu.Unlock()
	second.mu.Lock()
	defer second.mu.Unlock()
	if from.balance < amount || to.balance > math.MaxInt-amount {
		return false
	}
	from.balance -= amount
	to.balance += amount
	return true
}

// lock returns while it holds the mutex.
func (a *Account) lock() {
	a.mu.Lock()
}

// Close takes all money.
func (a *Account) Close() int {
	a.lock()
	rest := a.balance
	a.balance = 0
	a.mu.Unlock()
	return rest
}

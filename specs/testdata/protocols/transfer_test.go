package protocols

import (
	"math"
	"sync"
	"testing"
)

type Account struct {
	mu      sync.Mutex
	id      int
	balance int
}

// Transfer requires distinct account IDs and a nonnegative amount.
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

func (a *Account) Balance() int {
	a.mu.Lock()
	defer a.mu.Unlock()
	return a.balance
}

func TestTransfer(t *testing.T) {
	a := &Account{id: math.MinInt, balance: 100}
	b := &Account{id: math.MaxInt, balance: 100}
	var wg sync.WaitGroup
	for range 100 {
		wg.Go(func() {
			if !Transfer(a, b, 1) {
				t.Error("a to b failed")
			}
		})
		wg.Go(func() {
			if !Transfer(b, a, 1) {
				t.Error("b to a failed")
			}
		})
	}
	wg.Wait()
	if a.Balance() != 100 || b.Balance() != 100 {
		t.Fatal("unexpected balances")
	}
	full := &Account{id: 0, balance: math.MaxInt}
	if Transfer(a, full, 1) || Transfer(a, b, 101) {
		t.Fatal("accepted overflow or overdraft")
	}
}

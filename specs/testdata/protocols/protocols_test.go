// These are observations about Go for the proposed rules in concurrency-protocols.md.
// Probe the last operation without blocking and let every worker finish.
package protocols

import (
	"sync"
	"testing"
)

func TestSelectCanTakeReservedValue(t *testing.T) {
	c := make(chan int, 1)
	c <- 1
	var wg sync.WaitGroup
	wg.Go(func() {
		select {
		case <-c:
		default:
			t.Error("queued value was ready")
		}
	})
	wg.Wait()
	select {
	case <-c:
		t.Fatal("a second receive was ready")
	default:
	}
}

func TestSelectCanTakeReservedSlot(t *testing.T) {
	c := make(chan int, 1)
	var wg sync.WaitGroup
	wg.Go(func() {
		select {
		case c <- 1:
		default:
			t.Error("empty slot was ready")
		}
	})
	wg.Wait()
	select {
	case c <- 2:
		t.Fatal("a second send was ready")
	default:
	}
}

func TestDrainerCanStallBetweenJobs(t *testing.T) {
	jobs, other := make(chan int), make(chan struct{})
	var wg sync.WaitGroup
	wg.Go(func() {
		for range jobs {
			<-other
		}
	})
	jobs <- 1
	select {
	case jobs <- 2:
		t.Error("worker took a job while waiting for other")
	default:
	}
	close(other)
	close(jobs)
	wg.Wait()
}

type reply chan int

// Each worker passes a fresh request through the dispatcher. Any finite
// prefix can be extended. Supply the last answer by hand to clean up.
func TestGrowingChain(t *testing.T) {
	const depth = 1024
	jobs := make(chan reply)
	first := make(reply, 1)
	var wg sync.WaitGroup
	wg.Go(func() { jobs <- first })
	for i := 0; i < depth; i++ {
		prev := <-jobs
		wg.Go(func() {
			next := make(reply, 1)
			jobs <- next
			prev <- <-next
		})
	}
	last := <-jobs
	select {
	case <-first:
		t.Error("first answer available before the last")
	default:
	}
	last <- 42
	wg.Wait()
	if got := <-first; got != 42 {
		t.Errorf("got %d after supplying final answer", got)
	}
}

// A closed channel can still deliver a buffered message. Only a receive
// reporting ok == false observes closure for the close payload.
func TestCloseAfterBufferedSend(t *testing.T) {
	c := make(chan int, 1)
	c <- 0
	close(c)
	if v, ok := <-c; v != 0 || !ok {
		t.Fatal("lost the zero-valued message")
	}
	if v, ok := <-c; v != 0 || ok {
		t.Fatal("expected to observe closure")
	}
}

func TestCancellationCanRaceWithResult(t *testing.T) {
	for _, cancel := range []bool{false, true} {
		stop := make(chan struct{})
		out := make(chan int, 1)
		if cancel {
			close(stop)
		}
		var wg sync.WaitGroup
		wg.Go(func() {
			select {
			case out <- 42:
			case <-stop:
			}
		})
		wg.Wait()
		select {
		case v := <-out:
			if v != 42 {
				t.Errorf("unexpected result %d", v)
			}
		case <-stop:
		default:
			t.Fatal("neither outcome was ready")
		}
	}
}

// Done publishes the first phase. The worker can still be in the function
// when Wait returns, even if the caller runs immediately after the wakeup.
func TestDoneBeforeReturn(t *testing.T) {
	var wg sync.WaitGroup
	var x int
	release, returned := make(chan struct{}), make(chan struct{})
	wg.Add(1)
	go func() {
		defer close(returned)
		x = 42
		wg.Done()
		<-release
	}()
	wg.Wait()
	if x != 42 {
		t.Error("missing the published write")
	}
	select {
	case <-returned:
		t.Error("worker returned early")
	default:
	}
	close(release)
	<-returned
}

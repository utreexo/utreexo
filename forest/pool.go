package forest

import (
	"sync"
	"sync/atomic"
)

// workerPool is a lightweight persistent fork-join worker pool used by
// ApplyBatch and Open crash-recovery rebuilds. Workers sleep on a channel
// when idle and execute indexed tasks via dynamic atomic work-stealing.
type workerPool struct {
	workers int
	once    sync.Once
	jobs    chan poolJob
	closeCh chan struct{}
	closed  atomic.Bool
}

type poolJob struct {
	workerID int
	fn       func(workerID int)
	wg       *sync.WaitGroup
}

func newWorkerPool(workers int) *workerPool {
	if workers < 1 {
		workers = 1
	}
	return &workerPool{
		workers: workers,
		closeCh: make(chan struct{}),
	}
}

func (p *workerPool) start() {
	p.once.Do(func() {
		if p.workers <= 1 {
			return
		}
		p.jobs = make(chan poolJob, p.workers)
		for w := 0; w < p.workers; w++ {
			go func() {
				for {
					select {
					case job := <-p.jobs:
						job.fn(job.workerID)
						job.wg.Done()
					case <-p.closeCh:
						return
					}
				}
			}()
		}
	})
}

// close terminates all background pool goroutines. Safe to call multiple times.
func (p *workerPool) close() {
	if p == nil {
		return
	}
	if p.closed.Swap(true) {
		return
	}
	close(p.closeCh)
}

// parallelFor executes fn(workerID, itemIdx) for every itemIdx in [0, n) using
// up to p.workers goroutines. For small n or workers <= 1, it runs inline with
// zero synchronization overhead.
func (p *workerPool) parallelFor(n int, chunk int, fn func(workerID, itemIdx int)) {
	if n <= 0 {
		return
	}
	if chunk < 1 {
		chunk = 1
	}
	if p == nil || p.workers <= 1 || n <= chunk || p.closed.Load() {
		for i := 0; i < n; i++ {
			fn(0, i)
		}
		return
	}
	p.start()

	active := p.workers
	maxNeeded := (n + chunk - 1) / chunk
	if maxNeeded < active {
		active = maxNeeded
	}
	if active <= 1 {
		for i := 0; i < n; i++ {
			fn(0, i)
		}
		return
	}

	var next atomic.Int64
	var wg sync.WaitGroup
	wg.Add(active - 1)

	runWorker := func(wid int) {
		for {
			start := int(next.Add(int64(chunk))) - chunk
			if start >= n {
				return
			}
			end := start + chunk
			if end > n {
				end = n
			}
			for i := start; i < end; i++ {
				fn(wid, i)
			}
		}
	}

	for w := 1; w < active; w++ {
		p.jobs <- poolJob{workerID: w, fn: runWorker, wg: &wg}
	}
	// Run worker 0 on the calling goroutine to avoid wasting a thread.
	runWorker(0)
	wg.Wait()
}

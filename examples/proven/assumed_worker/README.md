# Assumed worker

Call `MatchesInput(42)`. The runtime worker sends 42 through a channel and returns the received value. The caller compares that result with 42.

```go
//golean:verify matchesInput : GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/assumed_worker/worker».Assumptions.preservesInput →
//golean:verify+   ∀ x : Int64, MatchesInput x = true
func MatchesInput(x int64) bool {
	return worker.Mirror(x) == x
}
```

## go-lean features

`//golean:opaque` on `Mirror` hides its body from Lean, so it can use a goroutine and a channel. Lean only knows its type and the laws that its `//golean:assume` directives write down: `preservesInput` and `preservesZero`. Neither law is an axiom. The caller names the one it needs as a condition of its own law. [Caller](assumed_worker.go) and [worker](worker/worker.go)

## Proof challenge

After introducing the condition and the input, `preservesInput x` provides exactly the equality needed by `simp`. The proof doesn't use `preservesZero`.

The checked theorem holds if the worker satisfies `preservesInput`. For the Go implementation, the argument for that comes from inspecting the channel exchange. The only sent value is the input, and the return reads that value. The verified caller law concerns the comparison after a normal return. [Lean proof](assumed_worker_proofs.lean)

```sh
go run ./cmd/go-lean verify ./examples/proven/assumed_worker
```

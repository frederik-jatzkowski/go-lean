package assumed_worker

import "github.com/frederik-jatzkowski/go-lean/examples/proven/assumed_worker/worker"

//golean:verify matchesInput : GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/assumed_worker/worker».Assumptions.preservesInput →
//golean:verify+   ∀ x : Int64, MatchesInput x = true
func MatchesInput(x int64) bool {
	return worker.Mirror(x) == x
}

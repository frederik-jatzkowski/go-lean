import assumed_worker.assumed_worker

namespace GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/assumed_worker».Proofs

theorem matchesInput : Laws.matchesInput := by
  intro preservesInput x
  have identity : GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/assumed_worker/worker».Mirror x = x := preservesInput x
  simp [MatchesInput, identity]

end GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/assumed_worker».Proofs

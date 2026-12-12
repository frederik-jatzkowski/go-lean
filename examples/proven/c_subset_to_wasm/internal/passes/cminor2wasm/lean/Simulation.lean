import internal.passes.cminor2wasm.lean.SimulationStep
import internal.passes.cminor2wasm.lean.SimulationCall
import internal.passes.cminor2wasm.lean.SimulationReturn
import internal.passes.cminor2wasm.lean.InitialAgreement
import lean_core.SimulationLemmas

namespace CminorToWasm

open Imp

theorem canonical_progress {p q table budget i source target next}
    (m : ModuleMatch p q table budget) (matched : Canonical p table budget i source target)
    (moved : Cminor.Step p source [] next)
    (sourceBound : Cminor.stackUsage source ≤ budget) (nextBound : Cminor.stackUsage next ≤ budget) :
    WasmProgress p q table budget i next target := by
  cases matched with
  | done => cases moved
  | @run src tgt cs ts mem bytes frames base prior fn kinds tail callers fresh frame code memory =>
    have bounded : base + src.stackBytes ≤ budget := by
      simpa only [Cminor.stackUsage, callers.usage, Nat.add_comm] using sourceBound
    cases moved
    case call lookup evaluated enter =>
      exact call_progress m callers fresh frame code memory rfl lookup evaluated enter nextBound
    case ret =>
      apply return_progress m callers fresh frame code memory bounded <;> assumption
    case finish evaluated =>
      exact finish_progress m callers frame code memory bounded evaluated
    all_goals
      exact local_progress m callers fresh frame code memory bounded (by constructor <;> assumption)

private theorem positive_prepend {p : Wasm.Program} {s m t : Wasm.State} {trace : Trace}
    (prefixRun : Runs (Wasm.Step p) s trace m) (suffixRun : Positive (Wasm.Step p) m [] t) :
    Positive (Wasm.Step p) s [] t := by
  cases prefixRun with
  | refl => exact suffixRun
  | next first rest =>
    obtain ⟨_, _, after, step, steps, _⟩ := suffixRun
    exact ⟨_, _, _, first, rest.append (.next step steps), (trace_empty _).symm⟩

theorem simMatch_simulation (p : Cminor.Program) (q : Wasm.Program) (budget : Nat)
    (start : Cminor.State) (bound : Bounded (Cminor.Step p) Cminor.stackUsage budget start) :
    Contracts.Simulation (Cminor.Step p) Cminor.Result (Wasm.Step q) Wasm.Result
      (SimMatch p q budget start) := by
  constructor
  · intro i s s' t trace related step
    obtain ⟨table, mid, compiled, reached, pending, related⟩ := related
    have silent := trace_empty trace
    subst trace
    have reachNext : Runs (Cminor.Step p) start [] s' := reached.append (.next step (.refl _))
    rcases canonical_progress compiled related step (bound [] s reached) (bound [] s' reachNext) with
      ⟨nextIndex, next, positive, matched⟩ | ⟨nextIndex, smaller, matched⟩
    · exact .inl ⟨nextIndex, next, positive_prepend pending positive, table, next, compiled, reachNext, .refl _, matched⟩
    · exact .inr ⟨rfl, nextIndex, smaller, table, mid, compiled, reachNext, pending, matched⟩
  · intro i s t value related result
    obtain ⟨_, _, _, _, pending, related⟩ := related
    cases result
    cases related with
    | done => exact ⟨_, pending, .returned⟩

/-- A bounded source invocation and its corresponding target execution. -/
def relate (budget : Nat) (p : Cminor.Program) (q : Wasm.Program)
    (i : Nat) (s : Cminor.State) (t : Wasm.State) : Prop :=
  ∃ start, Bounded (Cminor.Step p) Cminor.stackUsage budget start ∧ SimMatch p q budget start i s t

theorem relate_simulation (p : Cminor.Program) (q : Wasm.Program) (budget : Nat) :
    Contracts.Simulation (Cminor.Step p) Cminor.Result (Wasm.Step q) Wasm.Result (relate budget p q) := by
  constructor
  · intro i s s' t trace related step
    obtain ⟨start, bound, matched⟩ := related
    rcases (simMatch_simulation p q budget start bound).step matched step with
      ⟨j, t', moved, after⟩ | ⟨silent, j, smaller, after⟩
    · exact .inl ⟨j, t', moved, start, bound, after⟩
    · exact .inr ⟨silent, j, smaller, start, bound, after⟩
  · intro i s t value related result
    obtain ⟨start, bound, matched⟩ := related
    exact (simMatch_simulation p q budget start bound).result matched result

/-- The modeled Go lowering satisfies the frozen forward-simulation contract. -/
theorem correct (budget : Nat) (name : String) (small : budget < 2 ^ 32) :
    Contracts.CminorToWasm budget name (lower budget name) (relate budget) := by
  refine ⟨small, ?_⟩
  intro p args start initial representable _ bounded
  obtain ⟨target, f, next, i, compiled, exported, result, invoked, matched⟩ :=
    initial_simMatch (name := name) small representable initial bounded
  exact ⟨target, f, next, i, compiled, exported, result, invoked, ⟨start, bounded, matched⟩,
    relate_simulation p target budget⟩

end CminorToWasm

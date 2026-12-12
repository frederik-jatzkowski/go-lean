import lean_core.Contracts.ClightToCminor
import internal.passes.cminor2wasm.lean.Spec

namespace Contracts

open Imp

/-- Maximum number of explicit Wasm labels simultaneously active in code
emitted for a Cminor statement. Calls start a separate Wasm activation. -/
def wasmLabelDepth : Cminor.Stmt → Nat
  | .seq first next => max (wasmLabelDepth first) (wasmLabelDepth next)
  | .ite _ yes no => 1 + max (wasmLabelDepth yes) (wasmLabelDepth no)
  | .block body | .loop body => 1 + wasmLabelDepth body
  | _ => 0

/-- Index bounds for this lowering. Reserve one function for frame clearing
and one local in each source function for its saved stack pointer. The label
bound includes the implicit function label. -/
def Wasm32Representable (p : Cminor.Program) : Prop :=
  p.functions.length + 1 < 2 ^ 32 ∧
  ∀ f ∈ p.functions,
    f.params.length + f.locals.length + 1 < 2 ^ 32 ∧
    wasmLabelDepth f.body + 1 < 2 ^ 32

/-- A safe Cminor entry lowers to a Wasm function callable by the host at the
configured export name with the same i64 arguments. The export returns the
corresponding i64 result on source return.
The budget includes all live stack frames and must fit an i32 stack pointer. -/
def CminorToWasm (stackBudget : Nat) (exportName : String)
    (lower : Cminor.Program → Option Wasm.Program)
    (relate : Cminor.Program → Wasm.Program → Nat → Cminor.State → Wasm.State → Prop) :
    Prop :=
  stackBudget < 2 ^ 32 ∧
  ∀ p args start, Cminor.initial p args = some start →
    Wasm32Representable p →
    Safe (Cminor.Step p) Cminor.Result start →
    Bounded (Cminor.Step p) Cminor.stackUsage stackBudget start →
    ∃ q f next i, lower p = some q ∧ Wasm.exportedFunction q exportName = some f ∧
      f.result = some .i64 ∧ Wasm.hostInvoke q exportName (args.map Wasm.Value.i64) = some next ∧
      relate p q i start next ∧
      Simulation (Cminor.Step p) Cminor.Result (Wasm.Step q) Wasm.Result (relate p q)

end Contracts

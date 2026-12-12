import internal.passes.clight2cminor.lean.Spec

namespace Contracts

open Imp

/-- A forward simulation can take arbitrarily many target steps for one source
step. A silent source step can also stutter if its rank strictly decreases. -/
structure Simulation (source : S → Trace → S → Prop) (sourceResult : S → Core.Word → Prop)
    (target : T → Trace → T → Prop) (targetResult : T → Core.Word → Prop)
    (relate : Nat → S → T → Prop) : Prop where
  step : ∀ {i s s' t trace}, relate i s t → source s trace s' →
    (∃ j t', Positive target t trace t' ∧ relate j s' t') ∨
    (trace = [] ∧ ∃ j, j < i ∧ relate j s' t)
  result : ∀ {i s t value}, relate i s t → sourceResult s value →
    ∃ t', Runs target t [] t' ∧ targetResult t' value

/-- For every safe Clight entry, lowering provides a Cminor entry with the
same arguments and the agreed shadow-stack budget. The reached Cminor entry
is safe and uses at most the same number of live stack bytes. -/
def ClightToCminor (stackBudget : Nat) (lower : Clight.Program → Option Cminor.Program)
    (relate : Clight.Program → Cminor.Program → Nat → Clight.State → Cminor.State → Prop) :
    Prop :=
  ∀ p args start, Clight.initial p args = some start →
    Safe (Clight.Step p) Clight.Result start →
    Bounded (Clight.Step p) Clight.stackUsage stackBudget start →
    ∃ q next i, lower p = some q ∧ Cminor.initial q args = some next ∧
      Safe (Cminor.Step q) Cminor.Result next ∧
      Bounded (Cminor.Step q) Cminor.stackUsage stackBudget next ∧ relate p q i start next ∧
      Simulation (Clight.Step p) Clight.Result (Cminor.Step q) Cminor.Result (relate p q)

end Contracts

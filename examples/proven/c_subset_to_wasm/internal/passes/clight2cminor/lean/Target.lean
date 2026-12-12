import internal.passes.clight2cminor.lean.Spec

namespace ClightToCminor

open Core Imp

private def targetNext (p : Cminor.Program) : Cminor.State → Option Cminor.State
  | .done .. => none
  | .run f cs m =>
    match f.code with
    | .skip =>
      match f.kont with
      | [] => none
      | .seq next :: tail => some (.run {f with code := next, kont := tail} cs m)
      | .block :: tail => some (.run {f with kont := tail} cs m)
      | .loop body :: _ => some (.run {f with code := body} cs m)
    | .assign dst e => do
      let v ← Cminor.eval m f e
      let env ← Imp.set f.env dst v
      pure (.run {f with env, code := .skip} cs m)
    | .store a e => do
      let addr ← Cminor.eval m f a
      let value ← Cminor.eval m f e
      let next ← storeWord m addr value
      pure (.run {f with code := .skip} cs next)
    | .seq first next => some (.run {f with code := first, kont := .seq next :: f.kont} cs m)
    | .ite c yes no => do
      let b ← evalCondition (Cminor.eval m f c)
      pure (.run {f with code := if b then yes else no} cs m)
    | .block body => some (.run {f with code := body, kont := .block :: f.kont} cs m)
    | .loop body => some (.run {f with code := body, kont := .loop body :: f.kont} cs m)
    | .exit depth => do
      let k ← Cminor.exitTo f.kont depth
      pure (.run {f with code := .skip, kont := k} cs m)
    | .call dst fn args => do
      let callee ← p.functions[fn]?
      let values ← args.mapM (Cminor.eval m f)
      let (frame, next) ← Cminor.enter callee values m
      pure (.run frame (⟨dst, {f with code := .skip}⟩ :: cs) next)
    | .ret e => do
      let .Vint word ← Cminor.eval m f e | none
      match cs with
      | [] => some (.done word m)
      | caller :: tail => do
        let env ← Imp.set caller.frame.env caller.dst (.Vint word)
        pure (.run {caller.frame with env} tail m)

private theorem targetNext_step {p s t trace}
    (step : Cminor.Step p s trace t) : trace = [] ∧ targetNext p s = some t := by
  cases step <;> simp_all [targetNext, Cminor.eval]
  case call =>
    unfold Cminor.eval at *
    simp_all

theorem target_deterministic {p : Cminor.Program} {s t u : Cminor.State} {a b : Imp.Trace}
    (first : Cminor.Step p s a t) (second : Cminor.Step p s b u) : a = b ∧ t = u := by
  obtain ⟨ta, ea⟩ := targetNext_step first
  obtain ⟨tb, eb⟩ := targetNext_step second
  exact ⟨ta.trans tb.symm, Option.some.inj (ea.symm.trans eb)⟩

theorem target_terminal {p : Cminor.Program} {s t word trace}
    (result : Cminor.Result s word) (step : Cminor.Step p s trace t) : False := by
  cases result
  cases step

end ClightToCminor

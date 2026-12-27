import internal.passes.cminor2wasm.lean.Expressions

namespace CminorToWasm

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

theorem emitted_arguments_shape (ctx : «context») (es : List Cminor.Expr) (code : Code) (count : UInt64) :
    let lowered := «fold».list «emitArgument» (es.map IR.encodeExpr) ⟨ctx, code, count⟩
    decodeCode lowered.«field:Code» = decodeCode code ++ es.flatMap (exprCode ctx) ∧
    lowered.«field:Count» = count + UInt64.ofNat es.length := by
  induction es generalizing code count with
  | nil => simp [«fold».list]
  | cons e es ih =>
    simp only [«fold».list, List.map_cons, List.foldl_cons, «emitArgument»]
    obtain ⟨emitCode, emitCount⟩ := ih («seq» code («emitExpr» (IR.encodeExpr e) ctx)) (count + 1)
    exact ⟨by simpa [«fold».list, «emitArgument», «seq», decodeCode, exprCode, List.append_assoc] using emitCode,
      by simpa [«fold».list, «emitArgument», UInt64.ofNat_add, UInt64.add_assoc,
        UInt64.add_comm (1 : UInt64)] using emitCount⟩

inductive RepresentsArgs (bases : Bases) : List Value → List Wasm.Value → Prop where
  | nil : RepresentsArgs bases [] []
  | cons : Represents bases src target → RepresentsArgs bases rest values →
      RepresentsArgs bases (src :: rest) (target :: values)

theorem RepresentsArgs.length {bases src target} (h : RepresentsArgs bases src target) :
    target.length = src.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem RepresentsArgs.types {bases src target} (h : RepresentsArgs bases src target) :
    target.map Wasm.Value.ty = List.replicate src.length .i64 := by
  induction h with
  | nil => rfl
  | cons head _ ih => cases head <;> simp [Wasm.Value.ty, List.replicate_succ, ih]

theorem argumentList_runs {p : Wasm.Program} {bases : Bases} {mem : Mem}
    {src : Cminor.Activation} {ctx : «context»} {f cs st}
    (agreement : ExprEnv bases mem src ctx f.locals st) (args : List Cminor.Expr) {values : List Value}
    (evaluated : args.mapM (Cminor.eval mem src) = some values)
    (tail : List Wasm.Instr) (stack : List Wasm.Value) :
    ∃ reprs, RepresentsArgs bases values reprs ∧
      Runs (Wasm.Step p) (exprState f cs st (args.flatMap (exprCode ctx) ++ tail) stack) []
        (exprState f cs st tail (reprs.reverse ++ stack)) := by
  induction args generalizing values stack with
  | nil =>
    cases evaluated
    exact ⟨[], .nil, .refl _⟩
  | cons e es ih =>
    rw [List.mapM_cons] at evaluated
    obtain ⟨value, evaluatedHead, rest⟩ := Option.bind_eq_some_iff.mp evaluated
    obtain ⟨values', evaluatedTail, equality⟩ := Option.bind_eq_some_iff.mp rest
    cases equality
    obtain ⟨r, hr, first⟩ := expression_runs (p := p) agreement e evaluatedHead
      (es.flatMap (exprCode ctx) ++ tail) stack
    obtain ⟨rs, hrs, next⟩ := ih evaluatedTail (r :: stack)
    refine ⟨r :: rs, .cons hr hrs, ?_⟩
    simpa [List.append_assoc] using first.append next

end CminorToWasm

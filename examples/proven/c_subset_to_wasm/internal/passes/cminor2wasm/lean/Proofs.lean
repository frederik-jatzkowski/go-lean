import internal.passes.cminor2wasm.lean.Bridge

namespace CminorToWasm

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

/-- Prepending a successful primitive to an execution preserves its silent trace. -/
theorem runs_plain {p : Wasm.Program} {f : Wasm.Frame} {cs : List Wasm.Frame}
    {st st' : Wasm.Store} {op tail stack locals target}
    (prim : Wasm.prim op f.locals st f.stack = some (.ok (stack, locals, st')))
    (rest : Imp.Runs (Wasm.Step p) (.run { f with code := tail, stack, locals } cs st') [] target) :
    Imp.Runs (Wasm.Step p) (.run { f with code := .plain op :: tail } cs st) [] target :=
  .next (.plain prim) rest

private def binaryTail : Imp.Binop → List Wasm.Instr
  | .eq | .ne | .ltS | .ltU | .leS | .leU => [.plain (.convert .extendI32U)]
  | _ => []

private theorem binary_decode (op : Imp.Binop) :
    decodeCode («emitBinary» (ClightToCminor.encodeBinop op)) =
      .plain (.bin .i64 op) :: binaryTail op := by
  cases op <;> rfl

private theorem comparison_result {op : Imp.Binop} {x y n : Core.Word}
    (h : Imp.apply op x y = some n) :
    (match op with
    | .eq | .ne | .ltS | .ltU | .leS | .leU =>
        BitVec.ofNat 64 (BitVec.ofNat 32 n.toNat).toNat = n
    | _ => True) := by
  cases op <;> simp [Imp.apply] at h ⊢
  all_goals try (split at h <;> (subst n <;> decide))

/-- The actual binary emitter takes two i64 operands and leaves the Cminor result. -/
theorem binary_runs {p : Wasm.Program} {op x y n} (h : Imp.apply op x y = some n)
    (f : Wasm.Frame) (tail : List Wasm.Instr) (cs : List Wasm.Frame) (st : Wasm.Store) :
    Imp.Positive (Wasm.Step p)
      (.run { f with
        code := decodeCode («emitBinary» (ClightToCminor.encodeBinop op)) ++ tail
        stack := .i64 y :: .i64 x :: f.stack } cs st)
      [] (.run { f with code := tail, stack := .i64 n :: f.stack } cs st) := by
  rw [binary_decode]
  have narrowed := comparison_result h
  have main (v : Wasm.Value)
      (step : Wasm.binResult .i64 op x y = .ok v)
      (rest : Imp.Runs (Wasm.Step p)
        (.run { f with code := binaryTail op ++ tail, stack := v :: f.stack } cs st)
        [] (.run { f with code := tail, stack := .i64 n :: f.stack } cs st)) :
      Imp.Positive (Wasm.Step p)
        (.run { f with
          code := (.plain (.bin .i64 op) :: binaryTail op) ++ tail
          stack := .i64 y :: .i64 x :: f.stack } cs st) []
        (.run { f with code := tail, stack := .i64 n :: f.stack } cs st) := by
    refine ⟨[], [], _, Wasm.Step.plain (f := {f with stack := .i64 y :: .i64 x :: f.stack}) ?_,
      rest, rfl⟩
    simp [Wasm.prim, step, Except.map]
  cases op
  all_goals
    first
    | exact main (.i64 n) (by simp [Wasm.binResult, h]) (.refl _)
    | apply main (.i32 (BitVec.ofNat 32 n.toNat)) (by simp [Wasm.binResult, h])
      refine runs_plain (f := { f with stack := .i32 (BitVec.ofNat 32 n.toNat) :: f.stack }) ?_ (.refl _)
      change BitVec.ofNat 64 (BitVec.ofNat 32 n.toNat).toNat = n at narrowed
      simp only [Wasm.prim, narrowed]

end CminorToWasm

import internal.passes.cminor2wasm.lean.Control
import internal.passes.cminor2wasm.lean.Expressions

namespace CminorToWasm

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

theorem stmtCode_if (ctx : «context») (kinds : List Bool) (c : Cminor.Expr) (yes no : Cminor.Stmt) :
    stmtCode ctx kinds (.ite c yes no) =
      exprCode (withLabels ctx kinds) c ++
        [.plain (.eqz .i64), .ite none (stmtCode ctx (false :: kinds) no) (stmtCode ctx (false :: kinds) yes)] := by
  unfold stmtCode exprCode
  rw [IR.encodeStmt, «emitStmt».eq_def]
  rfl

theorem conditional_runs {p : Wasm.Program} {bases : Bases} {mem : Mem}
    {src : Cminor.Activation} {ctx : «context»} {kinds : List Bool} {f cs st}
    (agreement : ExprEnv bases mem src (withLabels ctx kinds) f.locals st)
    (c : Cminor.Expr) (yes no : Cminor.Stmt) {takeYes : Bool}
    (condition : Imp.evalCondition (Cminor.eval mem src c) = some takeYes)
    (tail : List Wasm.Instr) (stack : List Wasm.Value) :
    Runs (Wasm.Step p) (exprState f cs st (stmtCode ctx kinds (.ite c yes no) ++ tail) stack) []
      (.run (Wasm.inLabel { f with stack } none
        (stmtCode ctx (false :: kinds) (if takeYes then yes else no)) tail none) cs st) := by
  obtain ⟨v, evaluated, isTrue⟩ := Option.bind_eq_some_iff.mp condition
  cases v with
  | Vptr | Vundef => simp at isTrue
  | Vint n =>
    let noCode := stmtCode ctx (false :: kinds) no
    let yesCode := stmtCode ctx (false :: kinds) yes
    let ifCode : Wasm.Instr := .ite none noCode yesCode
    obtain ⟨tv, related, runCond⟩ := expression_runs (p := p) agreement c evaluated
      (.plain (.eqz .i64) :: ifCode :: tail) stack
    cases related
    have truth : (n != 0) = takeYes := by simpa [ne_eq] using isTrue
    have branch : Runs (Wasm.Step p)
        (exprState f cs st (.plain (.eqz .i64) :: ifCode :: tail) (.i64 n :: stack)) []
        (.run (Wasm.inLabel { f with stack } none
          (stmtCode ctx (false :: kinds) (if takeYes then yes else no)) tail none) cs st) := by
      by_cases zero : n = 0
      · subst n
        simp at truth
        subst takeYes
        apply runs_plain (f := {f with stack := .i64 0 :: stack}) rfl
        exact .next (Wasm.Step.ifTrue (f := f) (by decide : (1 : BitVec 32) ≠ 0)) (.refl _)
      · change n ≠ 0#64 at zero
        have take : takeYes = true := truth.symm.trans (bne_iff_ne.mpr zero)
        clear truth
        subst takeYes
        apply runs_plain (f := {f with stack := .i64 n :: stack})
          (stack := .i32 0 :: stack) (locals := f.locals) (st' := st)
        · simp [Wasm.prim, zero]
        exact .next (Wasm.Step.ifFalse (f := f)) (.refl _)
    simpa [stmtCode_if, List.append_assoc, ifCode, noCode, yesCode] using runCond.append branch

end CminorToWasm

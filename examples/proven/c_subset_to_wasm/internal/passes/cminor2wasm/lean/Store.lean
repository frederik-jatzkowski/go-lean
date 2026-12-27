import internal.passes.cminor2wasm.lean.Control
import internal.passes.cminor2wasm.lean.MemoryCorrespondence

namespace CminorToWasm

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

theorem stmtCode_store (ctx : «context») (kinds : List Bool) (a e : Cminor.Expr) :
    stmtCode ctx kinds (.store a e) =
      exprCode (withLabels ctx kinds) a ++
      .plain (.convert .wrapI64) :: (exprCode (withLabels ctx kinds) e ++ [.plain (.store .i64 0)]) := by
  unfold stmtCode exprCode
  rw [IR.encodeStmt, «emitStmt».eq_def]
  rfl

theorem store_runs {p : Wasm.Program} {bases : Bases} {mem updated : Mem}
    {frames : List (BlockID × Nat)} {limit : Nat} {src : Cminor.Activation}
    {ctx : «context»} {kinds : List Bool} {f cs st} {bytes : ByteArray}
    (agreement : ExprEnv bases mem src (withLabels ctx kinds) f.locals st)
    (layout : StackLayout 0 frames limit bases)
    (sizes : ∀ b addr, bases b = some addr → ∃ size, (b, size) ∈ frames ∧ mem.blockSize b = some size)
    (present : st.memory = some bytes) (limitFits : limit ≤ bytes.size)
    (a e : Cminor.Expr) {block offset : Nat} {n : Word}
    (address : Cminor.eval mem src a = some (.Vptr block offset))
    (value : Cminor.eval mem src e = some (.Vint n))
    (stored : storeWord mem (.Vptr block offset) (.Vint n) = some updated)
    (tail : List Wasm.Instr) (stack : List Wasm.Value) :
    ∃ next, next.size = bytes.size ∧ MemoryAgrees bases updated next ∧
      Runs (Wasm.Step p) (exprState f cs st (stmtCode ctx kinds (.store a e) ++ tail) stack) []
        (exprState f cs { st with memory := some next } tail stack) := by
  obtain ⟨memory, found, fits, agrees⟩ := agreement.memory
  have eq := Option.some.inj (found.symm.trans present)
  subst memory
  let afterAddr := .plain (.convert .wrapI64) ::
    (exprCode (withLabels ctx kinds) e ++ .plain (.store .i64 0) :: tail)
  obtain ⟨repr, represented, first⟩ := expression_runs (p := p) agreement a address afterAddr stack
  cases represented with
  | pointer mapped =>
    rename_i base
    obtain ⟨fitsAddress, next, written, size, agree⟩ :=
      agrees.store layout sizes limitFits fits mapped stored
    let addr := BitVec.ofNat 32 (BitVec.ofNat 64 (base + offset)).toNat
    obtain ⟨w, represented, evaluated⟩ := expression_runs (p := p) agreement e value
      (.plain (.store .i64 0) :: tail) (.i32 addr :: stack)
    cases represented
    have last : Runs (Wasm.Step p)
        (exprState f cs st (.plain (.store .i64 0) :: tail) (.i64 n :: .i32 addr :: stack)) []
        (exprState f cs { st with memory := some next } tail stack) := by
      refine runs_plain (f := {f with stack := .i64 n :: .i32 addr :: stack}) ?_ (.refl _)
      have addressNat : addr.toNat = base + offset := pointer_wrap base offset fitsAddress
      simp only [Wasm.prim, present, addressNat, Wasm.Value.ty,
        bne_self_eq_false, Bool.false_eq_true, ite_false, Except.map]
      simp [written]
    have rest : Runs (Wasm.Step p)
        (exprState f cs st afterAddr (.i64 (BitVec.ofNat 64 (base + offset)) :: stack)) []
        (exprState f cs { st with memory := some next } tail stack) :=
      runs_plain (f := {f with stack := .i64 (BitVec.ofNat 64 (base + offset)) :: stack}) rfl
        (evaluated.append last)
    refine ⟨next, size, agree, ?_⟩
    simpa [stmtCode_store, List.append_assoc, afterAddr] using first.append rest

end CminorToWasm

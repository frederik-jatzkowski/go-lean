import internal.passes.cminor2wasm.lean.Proofs
import internal.passes.cminor2wasm.lean.Invariants
import internal.passes.cminor2wasm.lean.Pointers
import lean_core.ImpByteLemmas
import lean_core.SimulationLemmas

namespace CminorToWasm

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

def exprCode (ctx : «context») (e : Cminor.Expr) : List Wasm.Instr :=
  decodeCode («emitExpr» (IR.encodeExpr e) ctx)

@[simp] theorem exprCode_int (ctx : «context») (word : Word) :
    exprCode ctx (.int word) = [.plain (.const (.i64 word))] := by
  unfold exprCode
  rw [IR.encodeExpr, «emitExpr».eq_def]
  change [Wasm.Instr.plain (.const (.i64 (BitVec.ofNat 64 (UInt64.ofNat word.toNat).toNat)))] = _
  congr
  apply BitVec.eq_of_toNat_eq
  simp

theorem exprCode_var (ctx : «context») (id : Id) (index : UInt64)
    (found : ctx.«field:Locals»[ClightToCminor.encodeId id]? = some index) :
    exprCode ctx (.var id) = [.plain (.localGet index.toNat)] := by
  unfold exprCode
  rw [IR.encodeExpr, «emitExpr».eq_def]
  change decodeCode («variable» (ClightToCminor.encodeId id) ctx LocalGet) = _
  simp [«variable», found, «instruction», decodeCode, decodeInstruction, LocalGet]

@[simp] theorem exprCode_addr (ctx : «context») (offset : Nat) :
    exprCode ctx (.addr offset) = [.plain (.localGet ctx.«field:StackBase».toNat),
      .plain (.convert .extendI32U), .plain (.const (.i64 (BitVec.ofNat 64 offset))), .plain (.bin .i64 .add)] := by
  unfold exprCode
  rw [IR.encodeExpr, «emitExpr».eq_def]
  change [Wasm.Instr.plain (.localGet ctx.«field:StackBase».toNat), .plain (.convert .extendI32U),
    .plain (.const (.i64 (BitVec.ofNat 64 (UInt64.ofNat offset).toNat))), .plain (.bin .i64 .add)] = _
  have wrapEq : BitVec.ofNat 64 (UInt64.ofNat offset).toNat = BitVec.ofNat 64 offset := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [wrapEq]

@[simp] theorem exprCode_offset (ctx : «context») (base displacement : Cminor.Expr) :
    exprCode ctx (.offset base displacement) =
      exprCode ctx base ++ exprCode ctx displacement ++ [.plain (.bin .i64 .add)] := by
  unfold exprCode
  rw [IR.encodeExpr, «emitExpr».eq_def]
  exact (List.append_assoc ..).symm

@[simp] theorem exprCode_load (ctx : «context») (address : Cminor.Expr) :
    exprCode ctx (.load address) =
      exprCode ctx address ++ [.plain (.convert .wrapI64), .plain (.load .i64 0)] := by
  unfold exprCode
  rw [IR.encodeExpr, «emitExpr».eq_def]
  rfl

@[simp] theorem exprCode_bin (ctx : «context») (op : Binop) (left right : Cminor.Expr) :
    exprCode ctx (.bin op left right) =
      exprCode ctx left ++ exprCode ctx right ++ decodeCode («emitBinary» (ClightToCminor.encodeBinop op)) := by
  unfold exprCode
  rw [IR.encodeExpr, «emitExpr».eq_def]
  exact (List.append_assoc ..).symm

end CminorToWasm

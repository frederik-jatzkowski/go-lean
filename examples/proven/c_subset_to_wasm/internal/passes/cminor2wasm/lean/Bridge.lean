import internal.passes.clight2cminor.lean.Bridge
import internal.passes.cminor2wasm.cminor2wasm

/-! Translate between the frozen IRs and the representations of the generated
compiler. Frame allocation, zeroing, call and label resolution, and stack
restoration all come from the generated Go model. -/
namespace CminorToWasm

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

namespace IR
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir»

def encodeExpr : Cminor.Expr → TargetExpr
  | .int word => .TargetExprInt ⟨UInt64.ofNat word.toNat⟩
  | .var name => .TargetExprVar ⟨ClightToCminor.encodeId name⟩
  | .addr offset => .TargetExprAddr ⟨UInt64.ofNat offset⟩
  | .offset base displacement => .TargetExprOffset ⟨encodeExpr base, encodeExpr displacement⟩
  | .load address => .TargetExprLoad ⟨encodeExpr address⟩
  | .bin op left right => .TargetExprBin ⟨ClightToCminor.encodeBinop op, encodeExpr left, encodeExpr right⟩

def encodeStmt : Cminor.Stmt → TargetStmt
  | .skip => .TargetStmtSkip ⟨⟩
  | .assign dst value => .TargetStmtAssign ⟨ClightToCminor.encodeId dst, encodeExpr value⟩
  | .store address value => .TargetStmtStore ⟨encodeExpr address, encodeExpr value⟩
  | .seq first second => .TargetStmtSeq ⟨encodeStmt first, encodeStmt second⟩
  | .ite c yes no => .TargetStmtIf ⟨encodeExpr c, encodeStmt yes, encodeStmt no⟩
  | .block body => .TargetStmtBlock ⟨encodeStmt body⟩
  | .loop body => .TargetStmtLoop ⟨encodeStmt body⟩
  | .exit depth => .TargetStmtExit ⟨UInt64.ofNat (min depth (2 ^ 64 - 1))⟩
  | .call dst fn args => .TargetStmtCall
      ⟨ClightToCminor.encodeId dst, ClightToCminor.encodeId fn, args.map encodeExpr⟩
  | .ret value => .TargetStmtReturn ⟨encodeExpr value⟩

def encodeFunction (f : Cminor.Function) : TargetFunction :=
  -- Any larger frame exceeds every contract budget and is unreachable in a
  -- bounded source invocation. Saturation keeps it from appearing smaller.
  ⟨f.params.map ClightToCminor.encodeId, f.locals.map ClightToCminor.encodeId,
    UInt64.ofNat (min f.stackSize (2 ^ 32)), encodeStmt f.body⟩

def encode (p : Cminor.Program) : TargetProgram :=
  ⟨p.functions.map encodeFunction, ClightToCminor.encodeId p.entry⟩
end IR

def decodeType (ty : UInt8) : Wasm.Ty :=
  if ty == I32 then .i32 else .i64

def decodeInstruction (i : Instruction) : Wasm.Instr :=
  let ty := decodeType i.«field:Type»
  let arg := i.«field:Arg».toNat
  match i.«field:Op» with
  | 0 => .plain .unreachable
  | 1 => .plain (.const (ty.int arg))
  | 2 => .plain (.bin ty (ClightToCminor.decodeBinop i.«field:Binop»))
  | 3 => .plain (.eqz ty)
  | 4 => .plain (.convert .wrapI64)
  | 5 => .plain (.convert .extendI32U)
  | 6 => .plain (.localGet arg)
  | 7 => .plain (.localSet arg)
  | 8 => .plain (.localTee arg)
  | 9 => .plain (.globalGet arg)
  | 10 => .plain (.globalSet arg)
  | 11 => .plain (.load ty (BitVec.ofNat 32 arg))
  | 12 => .plain (.store ty (BitVec.ofNat 32 arg))
  | 13 => .br arg
  | 14 => .brIf arg
  | 15 => .call arg
  | 16 => .ret
  | _ => .plain .unreachable

def decodeCode : Code → List Wasm.Instr
  | .Empty _ => []
  | .Sequence (.mk first second) => decodeCode first ++ decodeCode second
  | .Block (.mk body) => [.block none (decodeCode body)]
  | .Loop (.mk body) => [.loop none (decodeCode body)]
  | .If (.mk yes no) => [.ite none (decodeCode yes) (decodeCode no)]
  | .Instruction instruction => [decodeInstruction instruction]

def decodeFunction (f : Function) : Wasm.Function :=
  ⟨f.«field:Params».map decodeType, f.«field:Locals».map decodeType,
    f.«field:Result».map decodeType, decodeCode f.«field:Body»⟩

def decode (p : Program) : Wasm.Program :=
  { functions := p.«field:Functions».map decodeFunction
    exports := [⟨String.fromUTF8! ⟨p.«field:ExportName».toArray⟩, p.«field:ExportIndex».toNat⟩]
    globals := [⟨.i32 0, true⟩]
    memory := some ⟨p.«field:MemoryPages».toNat, ByteArray.empty⟩ }

def lower (stackBudget : Nat) (exportName : String) (p : Cminor.Program) : Option Wasm.Program :=
  if stackBudget < 2 ^ 32 then
    let ids := (List.range p.functions.length).toArray.map ClightToCminor.encodeId
    (Lower (IR.encode p) ids (UInt64.ofNat stackBudget) exportName.toUTF8.data.toList).map decode
  else none

end CminorToWasm

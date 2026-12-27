import internal.passes.clight2cminor.clight2cminor

/-! Representation conversions between the specification and generated IR.
The compiler itself is the generated `Lower` definition. -/
namespace ClightToCminor

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir»
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/clight2cminor»

/-- Minimal little-endian base-256 encoding. The empty list represents zero. -/
def encodeId (id : Nat) : ID :=
  if id = 0 then [] else UInt8.ofNat (id % 256) :: encodeId (id / 256)
termination_by id
decreasing_by omega

def decodeId : ID → Nat
  | [] => 0
  | byte :: rest => byte.toNat + 256 * decodeId rest

@[simp] theorem decode_encode_id (id : Nat) : decodeId (encodeId id) = id := by
  rw [encodeId]
  split
  · next h => simp [h, decodeId]
  · simp [decodeId, decode_encode_id (id / 256)]
    exact Nat.mod_add_div id 256
termination_by id
decreasing_by omega

theorem encode_id_injective {a b : Nat} (h : encodeId a = encodeId b) : a = b := by
  simpa using congrArg decodeId h

def encodeBinop : Imp.Binop → Binop
  | .add => Add
  | .sub => Sub
  | .mul => Mul
  | .divS => DivS
  | .divU => DivU
  | .remS => RemS
  | .remU => RemU
  | .eq => Eq
  | .ne => Ne
  | .ltS => LtS
  | .ltU => LtU
  | .leS => LeS
  | .leU => LeU

def decodeBinop : Binop → Imp.Binop
  | 0 => .add
  | 1 => .sub
  | 2 => .mul
  | 3 => .divS
  | 4 => .divU
  | 5 => .remS
  | 6 => .remU
  | 7 => .eq
  | 8 => .ne
  | 9 => .ltS
  | 10 => .ltU
  | 11 => .leS
  | 12 => .leU
  | _ => .add

@[simp] theorem decode_encode_binop (op : Imp.Binop) : decodeBinop (encodeBinop op) = op := by
  cases op <;> decide

def encodeExpr : Clight.Expr → Expr
  | .int word => .ExprInt ⟨UInt64.ofNat word.toNat⟩
  | .var name => .ExprVar ⟨encodeId name⟩
  | .addr base => .ExprAddr ⟨encodeId base⟩
  | .offset base displacement => .ExprOffset ⟨encodeExpr base, encodeExpr displacement⟩
  | .load address => .ExprLoad ⟨encodeExpr address⟩
  | .bin op left right => .ExprBin ⟨encodeBinop op, encodeExpr left, encodeExpr right⟩

def encodeStmt : Clight.Stmt → Stmt
  | .skip => .StmtSkip ⟨⟩
  | .assign dst value => .StmtAssign ⟨encodeId dst, encodeExpr value⟩
  | .store address value => .StmtStore ⟨encodeExpr address, encodeExpr value⟩
  | .seq first second => .StmtSeq ⟨encodeStmt first, encodeStmt second⟩
  | .ite condition yes no => .StmtIf ⟨encodeExpr condition, encodeStmt yes, encodeStmt no⟩
  | .while condition body => .StmtWhile ⟨encodeExpr condition, encodeStmt body⟩
  | .break => .StmtBreak ⟨⟩
  | .call dst fn args => .StmtCall ⟨encodeId dst, encodeId fn, args.map encodeExpr⟩
  | .ret value => .StmtReturn ⟨encodeExpr value⟩

def encodeFunc (f : Clight.Function) : Function :=
  ⟨f.params.map encodeId, f.locals.map encodeId,
    f.objects.map (fun (id, bytes) => ⟨encodeId id, UInt64.ofNat bytes⟩), encodeStmt f.body⟩

def encode (p : Clight.Program) : Program :=
  ⟨p.functions.map encodeFunc, encodeId p.entry⟩

def decodeExpr : TargetExpr → Cminor.Expr
  | .TargetExprInt ⟨word⟩ => .int (BitVec.ofNat 64 word.toNat)
  | .TargetExprVar ⟨name⟩ => .var (decodeId name)
  | .TargetExprAddr ⟨offset⟩ => .addr offset.toNat
  | .TargetExprOffset ⟨base, displacement⟩ => .offset (decodeExpr base) (decodeExpr displacement)
  | .TargetExprLoad ⟨address⟩ => .load (decodeExpr address)
  | .TargetExprBin ⟨op, left, right⟩ => .bin (decodeBinop op) (decodeExpr left) (decodeExpr right)

def decodeStmt : TargetStmt → Cminor.Stmt
  | .TargetStmtSkip _ => .skip
  | .TargetStmtAssign ⟨dst, value⟩ => .assign (decodeId dst) (decodeExpr value)
  | .TargetStmtStore ⟨address, value⟩ => .store (decodeExpr address) (decodeExpr value)
  | .TargetStmtSeq ⟨first, second⟩ => .seq (decodeStmt first) (decodeStmt second)
  | .TargetStmtIf ⟨condition, yes, no⟩ => .ite (decodeExpr condition) (decodeStmt yes) (decodeStmt no)
  | .TargetStmtBlock ⟨body⟩ => .block (decodeStmt body)
  | .TargetStmtLoop ⟨body⟩ => .loop (decodeStmt body)
  | .TargetStmtExit ⟨depth⟩ => .exit depth.toNat
  | .TargetStmtCall ⟨dst, fn, args⟩ => .call (decodeId dst) (decodeId fn) (args.map decodeExpr)
  | .TargetStmtReturn ⟨value⟩ => .ret (decodeExpr value)

def decodeFunc (f : TargetFunction) : Cminor.Function :=
  ⟨f.«field:Params».map decodeId, f.«field:Locals».map decodeId,
    f.«field:StackSize».toNat, decodeStmt f.«field:Body»⟩

def decode (p : TargetProgram) : Cminor.Program :=
  ⟨p.«field:Functions».map decodeFunc, decodeId p.«field:Entry»⟩

/-- Contract entry for invocations bounded below the UInt64 frame-size limit. -/
def lower (p : Clight.Program) : Option Cminor.Program :=
  some (decode (Lower (encode p)))

end ClightToCminor

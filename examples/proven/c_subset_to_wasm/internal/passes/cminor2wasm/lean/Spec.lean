import internal.passes.clight2cminor.lean.Spec

/-! Closed WebAssembly 1.0 integer fragment. Execution assumes validation; an
executed ill-typed instruction has no transition. A dynamic trap is terminal
and distinct from both getting stuck and returning a result. -/
namespace Wasm

open Imp

inductive Ty where
  | i32 | i64
  deriving DecidableEq, Repr

inductive Value where
  | i32 (n : BitVec 32)
  | i64 (n : BitVec 64)
  deriving DecidableEq, Repr

def Value.ty : Value → Ty
  | .i32 _ => .i32
  | .i64 _ => .i64

def Value.toNat : Value → Nat
  | .i32 n => n.toNat
  | .i64 n => n.toNat

def Ty.int : Ty → Nat → Value
  | .i32, n => .i32 (BitVec.ofNat 32 n)
  | .i64, n => .i64 (BitVec.ofNat 64 n)

def Ty.bytes : Ty → Nat
  | .i32 => 4
  | .i64 => 8

inductive Conversion where
  | wrapI64 | extendI32S | extendI32U

inductive Plain where
  | nop | unreachable | drop
  | const (value : Value)
  | bin (ty : Ty) (op : Binop)
  | eqz (ty : Ty)
  | convert (op : Conversion)
  | localGet (index : Nat)
  | localSet (index : Nat)
  | localTee (index : Nat)
  | globalGet (index : Nat)
  | globalSet (index : Nat)
  | load (ty : Ty) (offset : BitVec 32)
  | store (ty : Ty) (offset : BitVec 32)

inductive Instr where
  | plain (op : Plain)
  | block (result : Option Ty) (body : List Instr)
  | loop (result : Option Ty) (body : List Instr)
  | ite (result : Option Ty) (yes no : List Instr)
  | br (depth : Nat)
  | brIf (depth : Nat)
  | call (index : Nat)
  | ret

structure Function where
  params : List Ty
  locals : List Ty
  result : Option Ty
  body : List Instr

structure Global where
  value : Value
  mutable : Bool

def pageSize : Nat := 65536

structure Memory where
  pages : Nat
  data : ByteArray := ByteArray.empty

structure FunctionExport where
  name : String
  index : Nat

structure Program where
  functions : List Function
  exports : List FunctionExport := []
  globals : List Global := []
  memory : Option Memory := none

inductive Trap where
  | unreachable | memoryOutOfBounds | divideByZero | integerOverflow
  deriving DecidableEq, Repr

structure Store where
  globals : List Global
  memory : Option ByteArray

-- The operand stack has its top on the left. A label saves the part below its
-- entry height so instructions inside the label cannot pop that part.
structure Label where
  result : Option Ty
  next : List Instr
  saved : List Value
  restart : Option (List Instr) := none

structure Frame where
  locals : List Value
  stack : List Value
  code : List Instr
  labels : List Label
  result : Option Ty

inductive State where
  | run (frame : Frame) (callers : List Frame) (store : Store)
  | done (value : Option Value) (store : Store)
  | trapped (reason : Trap)

def enter (f : Function) (args : List Value) : Option Frame :=
  if args.map Value.ty == f.params then
    some ⟨args ++ f.locals.map (·.int 0), [], f.body, [⟨f.result, [], [], none⟩], f.result⟩
  else none

def initialStore (p : Program) : Option Store := do
  match p.memory with
  | none => pure ⟨p.globals, none⟩
  | some m =>
    let size := m.pages * pageSize
    if m.pages > 65536 || m.data.size > size then none
    else
      let bytes := m.data ++ ⟨Array.replicate (size - m.data.size) 0⟩
      some ⟨p.globals, some bytes⟩

def exportedFunction (p : Program) (name : String) : Option Function := do
  let names := p.exports.map FunctionExport.name
  if names.eraseDups != names || !p.exports.all (·.index < p.functions.length) then none else
    let selected ← p.exports.find? (·.name == name)
    p.functions[selected.index]?

/-- Instantiate the closed module and invoke one of its function exports by name. -/
def hostInvoke (p : Program) (exportName : String) (args : List Value) : Option State := do
  let f ← exportedFunction p exportName
  let frame ← enter f args
  let store ← initialStore p
  pure (.run frame [] store)

def changeLocal (locals : List Value) (i : Nat) (v : Value) : Option (List Value) := do
  let old ← locals[i]?
  if old.ty == v.ty then some (locals.set i v) else none

def changeGlobal (globals : List Global) (i : Nat) (v : Value) : Option (List Global) := do
  let old ← globals[i]?
  if old.mutable && old.value.ty == v.ty then some (globals.set i { old with value := v })
  else none

def binResult (out : BitVec w → Value) (op : Binop) (x y : BitVec w) : Except Trap Value :=
  match Imp.apply op x y with
  | some n =>
    match op with
    | .eq | .ne | .ltS | .ltU | .leS | .leU => .ok (.i32 (BitVec.ofNat 32 n.toNat))
    | _ => .ok (out n)
  | none => .error (if y == 0 then .divideByZero else .integerOverflow)

def readMemory (ty : Ty) (mem : ByteArray) (offset : Nat) : Except Trap Value :=
  match loadBytes (fun i => mem[i]?) offset ty.bytes with
  | some n => .ok (ty.int n)
  | none => .error .memoryOutOfBounds

def writeMemory (value : Value) (mem : ByteArray) (offset : Nat) : Except Trap ByteArray :=
  let write (bytes : ByteArray) (i : Nat) (b : UInt8) :=
    if h : i < bytes.size then some (bytes.set i b h) else none
  match storeBytes write mem offset value.toNat value.ty.bytes with
  | some bytes => .ok bytes
  | none => .error .memoryOutOfBounds

-- A straight-line instruction can fail its dynamic typing premise (none), trap,
-- or produce a new operand stack, local vector and store.
def prim (op : Plain) (locals : List Value) (store : Store) (stack : List Value) :
    Option (Except Trap (List Value × List Value × Store)) :=
  let next (stack) := some (.ok (stack, locals, store))
  let push (result : Except Trap Value) (stack) :=
    some (result.map fun v => (v :: stack, locals, store))
  match op, stack with
  | .nop, _ => next stack
  | .unreachable, _ => some (.error .unreachable)
  | .drop, _ :: rest => next rest
  | .const v, _ => next (v :: stack)
  | .bin .i32 op, .i32 y :: .i32 x :: rest => push (binResult .i32 op x y) rest
  | .bin .i64 op, .i64 y :: .i64 x :: rest => push (binResult .i64 op x y) rest
  | .eqz .i32, .i32 n :: rest => next (.i32 (if n == 0 then 1 else 0) :: rest)
  | .eqz .i64, .i64 n :: rest => next (.i32 (if n == 0 then 1 else 0) :: rest)
  | .convert .wrapI64, .i64 n :: rest => next (.i32 (BitVec.ofNat 32 n.toNat) :: rest)
  | .convert .extendI32S, .i32 n :: rest => next (.i64 (BitVec.ofInt 64 n.toInt) :: rest)
  | .convert .extendI32U, .i32 n :: rest => next (.i64 (BitVec.ofNat 64 n.toNat) :: rest)
  | .localGet i, _ => do
    let v ← locals[i]?
    next (v :: stack)
  | .localSet i, v :: rest => do
    let updated ← changeLocal locals i v
    some (.ok (rest, updated, store))
  | .localTee i, v :: _ => do
    let updated ← changeLocal locals i v
    some (.ok (stack, updated, store))
  | .globalGet i, _ => do
    let g ← store.globals[i]?
    next (g.value :: stack)
  | .globalSet i, v :: rest => do
    let globals ← changeGlobal store.globals i v
    some (.ok (rest, locals, { store with globals }))
  | .load ty offset, .i32 addr :: rest => do
    let mem ← store.memory
    push (readMemory ty mem (addr.toNat + offset.toNat)) rest
  | .store ty offset, v :: .i32 addr :: rest => do
    let mem ← store.memory
    if v.ty != ty then none else
      some ((writeMemory v mem (addr.toNat + offset.toNat)).map fun memory =>
        (rest, locals, { store with memory := some memory }))
  | _, _ => none

def resultStack (result : Option Ty) (stack : List Value) : Option (List Value) :=
  match result, stack with
  | none, _ => some []
  | some ty, v :: _ => if v.ty == ty then some [v] else none
  | some _, [] => none

def exactResult (result : Option Ty) (stack : List Value) : Option (List Value) := do
  let values ← resultStack result stack
  if values.length == stack.length then some values else none

def inLabel (f : Frame) (result : Option Ty) (body tail : List Instr)
    (restart : Option (List Instr)) : Frame :=
  { f with code := body, stack := [], labels := ⟨result, tail, f.stack, restart⟩ :: f.labels }

def followLabel (f : Frame) (l : Label) (outer : List Label) (values : List Value) : Frame :=
  { f with code := l.next, stack := values ++ l.saved, labels := outer }

def branch (f : Frame) (depth : Nat) : Option Frame := do
  let l ← f.labels[depth]?
  let outer := f.labels.drop (depth + 1)
  match l.restart with
  | some body =>
    -- MVP loop labels take zero operands even if the loop has a result type.
    some { f with stack := [], code := body, labels := l :: outer }
  | none =>
    let values ← resultStack l.result f.stack
    some (followLabel f l outer values)

def invoke (p : Program) (i : Nat) (stack : List Value) : Option (Frame × List Value) := do
  let callee ← p.functions[i]?
  let frame ← enter callee (stack.take callee.params.length).reverse
  pure (frame, stack.drop callee.params.length)

def finish (values : List Value) (callers : List Frame) (st : Store) : State :=
  match callers with
  | [] => .done values.head? st
  | caller :: rest => .run { caller with stack := values ++ caller.stack } rest st

inductive Step (p : Program) : State → Trace → State → Prop where
  | plain {f : Frame} : prim op f.locals st f.stack = some (.ok (stack, locals, st')) →
      Step p (.run { f with code := .plain op :: tail } cs st) []
        (.run { f with code := tail, stack, locals } cs st')
  | trap {f : Frame} : prim op f.locals st f.stack = some (.error reason) →
      Step p (.run { f with code := .plain op :: tail } cs st) [] (.trapped reason)
  | block {f : Frame} :
      Step p (.run { f with code := .block result body :: tail } cs st) []
        (.run (inLabel f result body tail none) cs st)
  | loop {f : Frame} :
      Step p (.run { f with code := .loop result body :: tail } cs st) []
        (.run (inLabel f result body tail (some body)) cs st)
  | ifTrue {f : Frame} : (c : BitVec 32) ≠ 0 →
      Step p (.run { f with code := .ite result yes no :: tail, stack := .i32 c :: rest } cs st) []
        (.run (inLabel { f with stack := rest } result yes tail none) cs st)
  | ifFalse {f : Frame} :
      Step p (.run { f with code := .ite result yes no :: tail, stack := .i32 0 :: rest } cs st) []
        (.run (inLabel { f with stack := rest } result no tail none) cs st)
  | br {f : Frame} : branch f depth = some target →
      Step p (.run { f with code := .br depth :: tail } cs st) [] (.run target cs st)
  | brIfTrue {f : Frame} : (c : BitVec 32) ≠ 0 →
      branch { f with stack := rest } depth = some target →
      Step p (.run { f with code := .brIf depth :: tail, stack := .i32 c :: rest } cs st) []
        (.run target cs st)
  | brIfFalse {f : Frame} :
      Step p (.run { f with code := .brIf depth :: tail, stack := .i32 0 :: rest } cs st) []
        (.run { f with code := tail, stack := rest } cs st)
  | endLabel {f : Frame} : exactResult l.result f.stack = some values →
      Step p (.run { f with code := [], labels := l :: outer } cs st) []
        (.run (followLabel f l outer values) cs st)
  | call {f : Frame} : invoke p i f.stack = some (callee, rest) →
      Step p (.run { f with code := .call i :: tail } cs st) []
        (.run callee ({ f with code := tail, stack := rest } :: cs) st)
  | ret {f : Frame} : resultStack f.result f.stack = some values →
      Step p (.run { f with code := .ret :: tail } cs st) [] (finish values cs st)
  | endFunction {f : Frame} : exactResult f.result f.stack = some values →
      Step p (.run { f with code := [], labels := [] } cs st) [] (finish values cs st)

inductive Result : State → Core.Word → Prop where
  | returned : Result (.done (some (.i64 n)) st) n

end Wasm

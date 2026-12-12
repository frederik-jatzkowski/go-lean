import lean_core.Memory

/-! Continuation machines for the integer-only source and stack-frame IRs. -/
namespace Imp

open Core

abbrev Id := Nat

-- Internal calls and memory changes are silent. No external actions are in this fragment.
inductive Event : Type
abbrev Trace := List Event

inductive Runs (step : S → Trace → S → Prop) : S → Trace → S → Prop where
  | refl (s) : Runs step s [] s
  | next : step s t s' → Runs step s' ts s'' → Runs step s (t ++ ts) s''

def Positive (step : S → Trace → S → Prop) (s : S) (t : Trace) (s'' : S) : Prop :=
  ∃ t₁ t₂ s', step s t₁ s' ∧ Runs step s' t₂ s'' ∧ t = t₁ ++ t₂

def Safe (step : S → Trace → S → Prop) (result : S → Word → Prop) (start : S) : Prop :=
  ∀ t s, Runs step start t s → (∃ n, result s n) ∨ ∃ u s', step s u s'

/-- A resource bound on all states reachable from this invocation, including
the peak usage of recursive and mutually recursive activations. -/
def Bounded (step : S → Trace → S → Prop) (usage : S → Nat) (budget : Nat) (start : S) :
    Prop :=
  ∀ trace s, Runs step start trace s → usage s ≤ budget

inductive Binop where
  | add | sub | mul | divS | divU | remS | remU | eq | ne | ltS | ltU | leS | leU
  deriving DecidableEq, Repr

def signedOverflow (x y : BitVec w) : Bool :=
  x.toInt == -(2 ^ (w - 1) : Int) && y.toInt == -1

def apply (op : Binop) (x y : BitVec w) : Option (BitVec w) :=
  let flag (b : Bool) := if b then 1 else 0
  match op with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mul => some (x * y)
  | .divS => if y == 0 || signedOverflow x y then none else some (x.sdiv y)
  | .divU => if y == 0 then none else some (x / y)
  | .remS => if y == 0 then none else some (x.srem y)
  | .remU => if y == 0 then none else some (x % y)
  | .eq => some (flag (x == y))
  | .ne => some (flag (x != y))
  | .ltS => some (flag (x.slt y))
  | .ltU => some (flag (x.ult y))
  | .leS => some (flag (x.sle y))
  | .leU => some (flag (x.ule y))

def loadBytes (read : Nat → Option UInt8) (offset : Nat) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => do
    let low ← read offset
    let high ← loadBytes read (offset + 1) n
    pure (low.toNat + 256 * high)

def storeBytes (write : M → Nat → UInt8 → Option M) (mem : M) (offset word : Nat) :
    Nat → Option M
  | 0 => some mem
  | n + 1 => do
    let updated ← write mem offset (UInt8.ofNat word)
    storeBytes write updated (offset + 1) (word / 256) n

def loadWord (mem : Mem) (address : Value) : Option Value := do
  let .Vptr block offset := address | none
  let word ← loadBytes (mem.load block) offset 8
  pure (.Vint (BitVec.ofNat 64 word))

def storeWord (mem : Mem) (address value : Value) : Option Mem := do
  let .Vptr block offset := address | none
  let .Vint word := value | none
  storeBytes (fun m i b => m.store block i b) mem offset word.toNat 8

abbrev Env := List (Id × Value)

def get (env : Env) (id : Id) : Option Value :=
  (env.find? fun entry => entry.1 == id).map Prod.snd

def set (env : Env) (id : Id) (v : Value) : Option Env := do
  let _ ← get env id
  pure (env.map fun entry => if entry.1 == id then (id, v) else entry)

inductive Expr (Addr : Type) where
  | int (word : Word)
  | var (name : Id)
  | addr (base : Addr)
  | offset (address displacement : Expr Addr)
  | load (address : Expr Addr)
  | bin (op : Binop) (left right : Expr Addr)

-- Pointer arithmetic is signed byte displacement within the same abstract block.
-- Dereference bounds are enforced by the memory interface.
def eval (mem : Mem) (env : Env) (address : A → Option Value) : Expr A → Option Value
  | .int n => some (.Vint n)
  | .var id => do
    let v ← get env id
    match v with
    | .Vundef => none
    | v => some v
  | .addr base => address base
  | .offset base displacement => do
    let .Vptr block offset ← eval mem env address base | none
    let .Vint n ← eval mem env address displacement | none
    let result := (offset : Int) + n.toInt
    if result < 0 then none else some (.Vptr block result.toNat)
  | .load base => do
    let addr ← eval mem env address base
    loadWord mem addr
  | .bin op lhs rhs => do
    let .Vint x ← eval mem env address lhs | none
    let .Vint y ← eval mem env address rhs | none
    let z ← apply op x y
    pure (.Vint z)

def evalCondition (r : Option Value) : Option Bool := do
  let .Vint n ← r | none
  pure (n != 0)

def bindLocals (params locals : List Id) (args : List Value) : Option Env :=
  if params.length == args.length && (params ++ locals).eraseDups == params ++ locals then
    some (params.zip args ++ locals.map (·, .Vundef))
  else none

end Imp

namespace Clight

open Core Imp

abbrev Expr := Imp.Expr Id

inductive Stmt where
  | skip
  | assign (dst : Id) (value : Expr)
  | store (address value : Expr)
  | seq (first second : Stmt)
  | ite (condition : Expr) (yes no : Stmt)
  | while (condition : Expr) (body : Stmt)
  | break
  | call (dst fn : Id) (args : List Expr)
  | ret (value : Expr)

structure Function where
  params : List Id
  locals : List Id
  objects : List (Id × Nat)
  body : Stmt

structure Program where
  functions : List Function
  entry : Id

inductive Kont where
  | seq (next : Stmt)
  | loop (condition : Expr) (body : Stmt)

structure Activation where
  env : Env
  objects : List (Id × BlockID)
  stackBytes : Nat
  code : Stmt
  kont : List Kont

structure Caller where
  dst : Id
  frame : Activation

inductive State where
  | run (frame : Activation) (callers : List Caller) (mem : Mem)
  | done (value : Word) (mem : Mem)

-- Only active frames contribute. Returning a word restores the saved caller;
-- frame addresses may be passed down but cannot escape through a return value
-- or be stored in memory by the integer-only store operation.
def stackUsage : State → Nat
  | .run f callers _ => f.stackBytes + (callers.map (·.frame.stackBytes)).sum
  | .done .. => 0

def allocateObjects (mem : Mem) : List (Id × Nat) → List (Id × BlockID) × Mem
  | [] => ([], mem)
  | (id, size) :: rest =>
    let (block, next) := mem.alloc size
    let (objects, final) := allocateObjects next rest
    ((id, block) :: objects, final)

def enter (f : Function) (args : List Value) (mem : Mem) : Option (Activation × Mem) := do
  let env ← bindLocals f.params f.locals args
  let ids := f.objects.map Prod.fst
  if ids.eraseDups != ids then none else
    let (objects, updated) := allocateObjects mem f.objects
    some (⟨env, objects, (f.objects.map Prod.snd).sum, f.body, []⟩, updated)

def initial (p : Program) (args : List Word) : Option State := do
  let f ← p.functions[p.entry]?
  let (frame, mem) ← enter f (args.map .Vint) Mem.empty
  pure (.run frame [] mem)

def eval (mem : Mem) (f : Activation) (e : Expr) : Option Value :=
  Imp.eval mem f.env (fun id => ((f.objects.find? (fun ob => ob.1 == id)).map
    (fun ob => .Vptr ob.2 0))) e

def breakTo : List Kont → Option (List Kont)
  | [] => none
  | .seq _ :: rest => breakTo rest
  | .loop .. :: rest => some rest

inductive Step (p : Program) : State → Trace → State → Prop where
  | assign {f : Activation} : eval m f e = some v → Imp.set f.env dst v = some env →
      Step p (.run { f with code := .assign dst e } cs m) []
        (.run { f with env, code := .skip } cs m)
  | store {f : Activation} : eval m f a = some addr → eval m f e = some v → storeWord m addr v = some m' →
      Step p (.run { f with code := .store a e } cs m) []
        (.run { f with code := .skip } cs m')
  | seq {f : Activation} :
      Step p (.run { f with code := .seq first next } cs m) []
        (.run { f with code := first, kont := .seq next :: f.kont } cs m)
  | next {f : Activation} :
      Step p (.run { f with code := .skip, kont := .seq next :: f.kont } cs m) []
        (.run { f with code := next } cs m)
  | ifTrue {f : Activation} : evalCondition (eval m f c) = some true →
      Step p (.run { f with code := .ite c yes no } cs m) []
        (.run { f with code := yes } cs m)
  | ifFalse {f : Activation} : evalCondition (eval m f c) = some false →
      Step p (.run { f with code := .ite c yes no } cs m) []
        (.run { f with code := no } cs m)
  | whileTrue {f : Activation} : evalCondition (eval m f c) = some true →
      Step p (.run { f with code := .while c body } cs m) []
        (.run { f with code := body, kont := .loop c body :: f.kont } cs m)
  | whileFalse {f : Activation} : evalCondition (eval m f c) = some false →
      Step p (.run { f with code := .while c body } cs m) []
        (.run { f with code := .skip } cs m)
  | repeat {f : Activation} :
      Step p (.run { f with code := .skip, kont := .loop c body :: f.kont } cs m) []
        (.run { f with code := .while c body } cs m)
  | break {f : Activation} : breakTo f.kont = some k →
      Step p (.run { f with code := .break } cs m) []
        (.run { f with code := .skip, kont := k } cs m)
  | call {f : Activation} {args : List Expr} : p.functions[fn]? = some callee → args.mapM (eval m f) = some values →
      enter callee values m = some (frame, m') →
      Step p (.run { f with code := .call dst fn args } cs m) []
        (.run frame (⟨dst, { f with code := .skip }⟩ :: cs) m')
  | ret {f caller : Activation} : eval m f e = some (.Vint n) → Imp.set caller.env dst (.Vint n) = some env →
      Step p (.run { f with code := .ret e } (⟨dst, caller⟩ :: cs) m) []
        (.run { caller with env } cs m)
  | finish {f : Activation} : eval m f e = some (.Vint n) →
      Step p (.run { f with code := .ret e } [] m) [] (.done n m)

inductive Result : State → Word → Prop where
  | returned : Result (.done n mem) n

end Clight

namespace Cminor

open Core Imp

-- Address constants are byte offsets in the current activation's explicit stack block.
abbrev Expr := Imp.Expr Nat

inductive Stmt where
  | skip
  | assign (dst : Id) (value : Expr)
  | store (address value : Expr)
  | seq (first second : Stmt)
  | ite (condition : Expr) (yes no : Stmt)
  | block (body : Stmt)
  | loop (body : Stmt)
  | exit (depth : Nat)
  | call (dst fn : Id) (args : List Expr)
  | ret (value : Expr)

structure Function where
  params : List Id
  locals : List Id
  stackSize : Nat
  body : Stmt

structure Program where
  functions : List Function
  entry : Id

inductive Kont where
  | seq (next : Stmt)
  | block
  | loop (body : Stmt)

structure Activation where
  env : Env
  stackBlock : BlockID
  stackBytes : Nat
  code : Stmt
  kont : List Kont

structure Caller where
  dst : Id
  frame : Activation

inductive State where
  | run (frame : Activation) (callers : List Caller) (mem : Mem)
  | done (value : Word) (mem : Mem)

-- The explicit frame size is the number of linear-memory bytes needed by
-- that activation. Caller frames stay live across direct calls.
def stackUsage : State → Nat
  | .run f callers _ => f.stackBytes + (callers.map (·.frame.stackBytes)).sum
  | .done .. => 0

def enter (f : Function) (args : List Value) (mem : Mem) : Option (Activation × Mem) := do
  let env ← bindLocals f.params f.locals args
  let (block, updated) := mem.alloc f.stackSize
  pure (⟨env, block, f.stackSize, f.body, []⟩, updated)

def initial (p : Program) (args : List Word) : Option State := do
  let f ← p.functions[p.entry]?
  let (frame, mem) ← enter f (args.map .Vint) Mem.empty
  pure (.run frame [] mem)

def eval (mem : Mem) (f : Activation) (e : Expr) : Option Value :=
  Imp.eval mem f.env (fun offset => some (.Vptr f.stackBlock offset)) e

def exitTo : List Kont → Nat → Option (List Kont)
  | [], _ => none
  | .block :: rest, 0 => some rest
  | .block :: rest, n + 1 => exitTo rest n
  | _ :: rest, n => exitTo rest n

inductive Step (p : Program) : State → Trace → State → Prop where
  | assign {f : Activation} : eval m f e = some v → Imp.set f.env dst v = some env →
      Step p (.run { f with code := .assign dst e } cs m) []
        (.run { f with env, code := .skip } cs m)
  | store {f : Activation} : eval m f a = some addr → eval m f e = some v → storeWord m addr v = some m' →
      Step p (.run { f with code := .store a e } cs m) []
        (.run { f with code := .skip } cs m')
  | seq {f : Activation} :
      Step p (.run { f with code := .seq first next } cs m) []
        (.run { f with code := first, kont := .seq next :: f.kont } cs m)
  | next {f : Activation} :
      Step p (.run { f with code := .skip, kont := .seq next :: f.kont } cs m) []
        (.run { f with code := next } cs m)
  | ifTrue {f : Activation} : evalCondition (eval m f c) = some true →
      Step p (.run { f with code := .ite c yes no } cs m) []
        (.run { f with code := yes } cs m)
  | ifFalse {f : Activation} : evalCondition (eval m f c) = some false →
      Step p (.run { f with code := .ite c yes no } cs m) []
        (.run { f with code := no } cs m)
  | block {f : Activation} :
      Step p (.run { f with code := .block body } cs m) []
        (.run { f with code := body, kont := .block :: f.kont } cs m)
  | endBlock {f : Activation} :
      Step p (.run { f with code := .skip, kont := .block :: f.kont } cs m) []
        (.run { f with code := .skip } cs m)
  | loop {f : Activation} :
      Step p (.run { f with code := .loop body } cs m) []
        (.run { f with code := body, kont := .loop body :: f.kont } cs m)
  | repeat {f : Activation} :
      Step p (.run { f with code := .skip, kont := .loop body :: f.kont } cs m) []
        (.run { f with code := body, kont := .loop body :: f.kont } cs m)
  | exit {f : Activation} : exitTo f.kont depth = some k →
      Step p (.run { f with code := .exit depth } cs m) []
        (.run { f with code := .skip, kont := k } cs m)
  | call {f : Activation} {args : List Expr} : p.functions[fn]? = some callee → args.mapM (eval m f) = some values →
      enter callee values m = some (frame, m') →
      Step p (.run { f with code := .call dst fn args } cs m) []
        (.run frame (⟨dst, { f with code := .skip }⟩ :: cs) m')
  | ret {f caller : Activation} : eval m f e = some (.Vint n) → Imp.set caller.env dst (.Vint n) = some env →
      Step p (.run { f with code := .ret e } (⟨dst, caller⟩ :: cs) m) []
        (.run { caller with env } cs m)
  | finish {f : Activation} : eval m f e = some (.Vint n) →
      Step p (.run { f with code := .ret e } [] m) [] (.done n m)

inductive Result : State → Word → Prop where
  | returned : Result (.done n mem) n

end Cminor

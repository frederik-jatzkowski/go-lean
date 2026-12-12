import internal.passes.cminor2wasm.lean.Spec

namespace Wasm.SpecEval

-- The returned witness checks each executable transition against the relation.
def endCode (p : Program) (f : Frame) (cs : List Frame) (st : Store) (labels : List Label) :
    Option { next // Step p (.run { f with code := [], labels } cs st) [] next } :=
  match labels with
  | [] =>
    match h : exactResult f.result f.stack with
    | none => none
    | some values => some ⟨finish values cs st, Step.endFunction (f := f) h⟩
  | l :: outer =>
    match h : exactResult l.result f.stack with
    | none => none
    | some values => some ⟨.run (followLabel f l outer values) cs st, Step.endLabel (f := f) h⟩

def stepRun (p : Program) (f : Frame) (cs : List Frame) (st : Store) (code : List Instr) :
    Option { next // Step p (.run { f with code } cs st) [] next } :=
  match code with
  | [] => endCode p f cs st f.labels
  | .plain op :: tail =>
    match h : prim op f.locals st f.stack with
    | none => none
    | some (.error reason) => some ⟨.trapped reason, Step.trap (f := f) h⟩
    | some (.ok (stack, locals, st')) =>
      some ⟨.run { f with code := tail, stack, locals } cs st', Step.plain (f := f) h⟩
  | .block result body :: tail =>
    some ⟨.run (inLabel f result body tail none) cs st, Step.block (f := f)⟩
  | .loop result body :: tail =>
    some ⟨.run (inLabel f result body tail (some body)) cs st, Step.loop (f := f)⟩
  | .ite result yes no :: tail =>
    match hs : f.stack with
    | .i32 c :: rest =>
      if h : c = 0 then
        some ⟨.run (inLabel { f with stack := rest } result no tail none) cs st, by
          simpa only [hs, h] using (Step.ifFalse (p := p) (f := f)
            (result := result) (yes := yes) (no := no) (tail := tail)
            (rest := rest) (cs := cs) (st := st))⟩
      else
        some ⟨.run (inLabel { f with stack := rest } result yes tail none) cs st, by
          simpa only [hs] using (Step.ifTrue (p := p) (f := f)
            (result := result) (yes := yes) (no := no) (tail := tail)
            (rest := rest) (cs := cs) (st := st) h)⟩
    | _ => none
  | .br depth :: _ =>
    match h : branch f depth with
    | none => none
    | some next => some ⟨.run next cs st, Step.br (f := f) h⟩
  | .brIf depth :: tail =>
    match hs : f.stack with
    | .i32 c :: rest =>
      if h : c = 0 then
        some ⟨.run { f with code := tail, stack := rest } cs st, by
          simpa only [hs, h] using (Step.brIfFalse (p := p) (f := f)
            (depth := depth) (tail := tail) (rest := rest) (cs := cs) (st := st))⟩
      else
        match hb : branch { f with stack := rest } depth with
        | none => none
        | some next => some ⟨.run next cs st, by
          simpa only [hs] using (Step.brIfTrue (p := p) (f := f)
            (depth := depth) (tail := tail) (cs := cs) (st := st) h hb)⟩
    | _ => none
  | .call i :: tail =>
    match h : invoke p i f.stack with
    | none => none
    | some (callee, rest) =>
      some ⟨.run callee ({ f with code := tail, stack := rest } :: cs) st, Step.call (f := f) h⟩
  | .ret :: _ =>
    match h : resultStack f.result f.stack with
    | none => none
    | some values => some ⟨finish values cs st, Step.ret (f := f) h⟩

def next (p : Program) (s : State) : Option { t // Step p s [] t } :=
  match s with
  | .run f cs st => stepRun p f cs st f.code
  | .done .. | .trapped .. => none

inductive Outcome where
  | returned (result : Option Value)
  | trapped (reason : Trap)
  | stuck | exhausted | invalidEntry
  deriving DecidableEq, Repr

def run (p : Program) (fuel : Nat) (s : State) : Outcome :=
  match s with
  | .done result _ => .returned result
  | .trapped reason => .trapped reason
  | .run .. =>
    match fuel with
    | 0 => .exhausted
    | n + 1 =>
      match next p s with
      | none => .stuck
      | some t => run p n t.val

def eval (p : Program) (exportName : String) (args : List Value := []) (fuel : Nat := 300) : Outcome :=
  match hostInvoke p exportName args with
  | none => .invalidEntry
  | some s => run p fuel s

end Wasm.SpecEval

namespace Wasm.SpecEval

open Imp

private def unary (op : Plain) : Instr := .plain op
private def c32 (n : BitVec 32) : Instr := unary (.const (.i32 n))
private def c64 (n : BitVec 64) : Instr := unary (.const (.i64 n))
private def i32 (op : Binop) : Instr := unary (.bin .i32 op)
private def i64 (op : Binop) : Instr := unary (.bin .i64 op)
private def lget (i : Nat) : Instr := unary (.localGet i)
private def lset (i : Nat) : Instr := unary (.localSet i)
private def gget (i : Nat) : Instr := unary (.globalGet i)
private def gset (i : Nat) : Instr := unary (.globalSet i)
private def load64 (i : BitVec 32 := 0) : Instr := unary (.load .i64 i)
private def load32 (i : BitVec 32 := 0) : Instr := unary (.load .i32 i)
private def store64 (i : BitVec 32 := 0) : Instr := unary (.store .i64 i)
private def store32 (i : BitVec 32 := 0) : Instr := unary (.store .i32 i)

private def r32 (n : BitVec 32) : Outcome := .returned (some (.i32 n))
private def r64 (n : BitVec 64) : Outcome := .returned (some (.i64 n))
private def void : Outcome := .returned none

private def program (body : List Instr) (result : Option Ty := some .i64)
    (locals : List Ty := []) (rest : List Function := [])
    (globals : List Global := []) (memory : Option Memory := none) : Program :=
  ⟨⟨[], locals, result, body⟩ :: rest, [⟨"main", 0⟩], globals, memory⟩

private def memoryProgram (body : List Instr) (result : Option Ty := some .i64)
    (pages : Nat := 1) (data : ByteArray := ByteArray.empty) : Program :=
  program body result (memory := some ⟨pages, data⟩)

private def check (name : String) (p : Program) (want : Outcome)
    (args : List Value := []) (fuel : Nat := 300) (exportName : String := "main") : IO Unit := do
  let got := eval p exportName args fuel
  if got != want then
    throw (IO.userError s!"{name}: expected {repr want}, got {repr got}")
  IO.println s!"PASS {name}"

-- Integer operations and type conversions.
#eval check "i64 addition wraps" (program [c64 (-1), c64 1, i64 .add]) (r64 0)
#eval check "i32 addition wraps" (program [c32 (-1), c32 1, i32 .add] (some .i32)) (r32 0)
#eval check "i64 subtraction is lhs minus rhs" (program [c64 2, c64 3, i64 .sub]) (r64 (-1))
#eval check "i64 multiplication wraps" (program [c64 (2^63), c64 2, i64 .mul]) (r64 0)
#eval check "i64 signed division truncates toward zero" (program [c64 (-7), c64 3, i64 .divS]) (r64 (-2))
#eval check "i64 unsigned division" (program [c64 (-1), c64 2, i64 .divU]) (r64 (2^63 - 1))
#eval check "i32 unsigned division" (program [c32 (-1), c32 2, i32 .divU] (some .i32)) (r32 (2^31 - 1))
#eval check "i64 signed remainder follows dividend" (program [c64 (-7), c64 3, i64 .remS]) (r64 (-1))
#eval check "i64 unsigned remainder" (program [c64 (-1), c64 2, i64 .remU]) (r64 1)
#eval check "signed remainder min divided by minus one" (program [c64 (2^63), c64 (-1), i64 .remS]) (r64 0)
#eval check "signed division overflow traps" (program [c64 (2^63), c64 (-1), i64 .divS]) (.trapped .integerOverflow)
#eval check "unsigned division by zero traps" (program [c64 1, c64 0, i64 .divU]) (.trapped .divideByZero)
#eval check "signed remainder by zero traps" (program [c64 1, c64 0, i64 .remS]) (.trapped .divideByZero)
#eval check "i64 equality is i32" (program [c64 3, c64 3, i64 .eq] (some .i32)) (r32 1)
#eval check "signed less than" (program [c64 (-1), c64 0, i64 .ltS] (some .i32)) (r32 1)
#eval check "unsigned less than" (program [c64 (-1), c64 0, i64 .ltU] (some .i32)) (r32 0)
#eval check "unsigned less or equal" (program [c64 (-1), c64 (-1), i64 .leU] (some .i32)) (r32 1)
#eval check "i64 eqz is i32" (program [c64 0, unary (.eqz .i64)] (some .i32)) (r32 1)
#eval check "i32 nonzero eqz is false" (program [c32 1, unary (.eqz .i32)] (some .i32)) (r32 0)
#eval check "i64 wrap to i32" (program [c64 4294967299, unary (.convert .wrapI64)] (some .i32)) (r32 3)
#eval check "i32 sign extend" (program [c32 (-1), unary (.convert .extendI32S)]) (r64 (-1))
#eval check "i32 zero extend" (program [c32 (-1), unary (.convert .extendI32U)]) (r64 4294967295)

-- Structured control and stack boundaries.
#eval check "empty void function" (program [] none) void
#eval check "block result and saved operand" (program [c64 9, .block (some .i64) [c64 2], i64 .sub]) (r64 7)
#eval check "branch zero keeps result and discards extras" (program [
  c64 1, .block (some .i64) [c64 999, c64 5, .br 0, unary .unreachable], i64 .add]) (r64 6)
#eval check "branch one unwinds inner label" (program [
  .block (some .i64) [.block none [c64 12, .br 1], unary .unreachable]]) (r64 12)
#eval check "branch two unwinds multiple inner labels" (program [
  .block (some .i64) [.block none [.block none [c64 29, .br 2]], unary .unreachable]]) (r64 29)
#eval check "branch to implicit function label" (program [c64 47, .br 0, unary .unreachable]) (r64 47)
#eval check "nested branch to implicit function label" (program [
  .block none [.loop none [c64 101, .br 2]], unary .unreachable]) (r64 101)
#eval check "br_if true removes condition and preserves result" (program [
  .block (some .i64) [c64 6, c32 2, .brIf 0, unary .unreachable]]) (r64 6)
#eval check "br_if false leaves branch operands in place" (program [
  .block (some .i64) [c64 6, c32 0, .brIf 0, c64 2, i64 .add]]) (r64 8)
#eval check "br_if true accepts high-bit i32" (program [
  .block (some .i64) [c64 4, c32 (2^31), .brIf 0, unary .unreachable]]) (r64 4)
#eval check "if true produces result" (program [
  c32 1, .ite (some .i64) [c64 8] [unary .unreachable]]) (r64 8)
#eval check "if false produces result" (program [
  c32 0, .ite (some .i64) [unary .unreachable] [c64 9]]) (r64 9)
#eval check "if is a branch target" (program [
  c32 1, .ite (some .i64) [c64 14, .br 0, unary .unreachable] [c64 0]]) (r64 14)
#eval check "explicit return unwinds labels" (program [
  .block none [.block none [c64 31, .ret]], unary .unreachable]) (r64 31)
#eval check "loop natural result" (program [.loop (some .i64) [c64 27]]) (r64 27)
#eval check "loop restart arity zero despite result type" (program [
  c32 2, lset 0, .loop (some .i64) [
    lget 0, c32 1, i32 .sub, unary (.localTee 0), .brIf 0, c64 13]]
  (locals := [.i32])) (r64 13)
#eval check "loop branch discards transient operands" (program [
  c32 2, lset 0, .loop (some .i64) [
    c64 99, lget 0, c32 1, i32 .sub, unary (.localTee 0), .brIf 0, unary .drop, c64 71]]
  (locals := [.i32])) (r64 71)
#eval check "branch outside active labels is stuck" (program [.br 1]) .stuck
#eval check "i64 is invalid as br_if condition" (program [c64 0, .brIf 0]) .stuck
#eval check "i64 is invalid as if condition" (program [c64 1, .ite none [] []]) .stuck
#eval check "block cannot drop saved operands" (program [c64 2, .block none [unary .drop]]) .stuck
#eval check "block fallthrough rejects surplus operands" (program [.block none [c64 2], c64 1]) .stuck
#eval check "branch requires label result" (program [.block (some .i64) [.br 0]]) .stuck
#eval check "arithmetic operand underflow is stuck" (program [c64 1, i64 .add]) .stuck
#eval check "arithmetic operand mismatch is stuck" (program [c64 1, c32 1, i64 .add]) .stuck
#eval check "function fallthrough requires result" (program []) .stuck
#eval check "function result type mismatch is stuck" (program [c32 1]) .stuck
#eval check "unreachable traps" (program [unary .unreachable]) (.trapped .unreachable)
#eval check "infinite loop consumes fuel" (program [.loop none [.br 0]]) .exhausted

-- Linear memory uses the unsigned i32 address plus a non-wrapping offset.
#eval check "memory initializes to zero" (memoryProgram [c32 159, load64 0]) (r64 0)
#eval check "i64 store and load" (memoryProgram [c32 8, c64 (-2), store64 0, c32 8, load64 0]) (r64 (-2))
#eval check "unaligned i64 accesses" (memoryProgram [c32 1, c64 8192, store64 0, c32 1, load64 0]) (r64 8192)
#eval check "load immediate uses byte offsets" (memoryProgram [c32 1, load64 1]
  (data := ⟨#[4, 5, 6, 7]⟩)) (r64 1798)
#eval check "store immediate adds dynamic address" (memoryProgram [
  c32 2, c64 258, store64 1, c32 3, load64 0]) (r64 258)
#eval check "little-endian i32 load of i64 store" (memoryProgram [
  c32 0, c64 72623859790382856, store64 0, c32 4, load32 0] (some .i32)) (r32 16909060)
#eval check "little-endian overlap" (memoryProgram [
  c32 0, c64 (-1), store64 0, c32 2, c32 0, store32 0, c32 0, load64 0]) (r64 18446462598732906495)
#eval check "last in-bounds i64" (memoryProgram [
  c32 65528, c64 66, store64 0, c32 65528, load64 0]) (r64 66)
#eval check "i64 load straddles end" (memoryProgram [c32 65529, load64 0]) (.trapped .memoryOutOfBounds)
#eval check "i64 store straddles end" (memoryProgram [c32 65529, c64 1, store64 0]) (.trapped .memoryOutOfBounds)
#eval check "zero-page memory traps" (memoryProgram [c32 0, load64 0] (pages := 0)) (.trapped .memoryOutOfBounds)
#eval check "offset addition cannot wrap" (memoryProgram [c32 (-1), load64 1]) (.trapped .memoryOutOfBounds)
#eval check "i32 address is unsigned" (memoryProgram [c32 (2^31), load64 0]) (.trapped .memoryOutOfBounds)
#eval check "access may cross allocated pages" (memoryProgram [
  c32 65535, c64 99, store64 0, c32 65535, load64 0] (pages := 2)) (r64 99)
#eval check "i64 memory address is stuck" (memoryProgram [c64 0, load64 0]) .stuck
#eval check "memory instruction without memory is stuck" (program [c32 0, load64 0]) .stuck
#eval check "store operand with wrong type is stuck" (memoryProgram [c32 0, c32 0, store64 0]) .stuck
#eval check "memory initializer must fit" (memoryProgram [] (pages := 0) (data := ⟨#[1]⟩)) .invalidEntry
#eval check "initial pages must fit memory32" (memoryProgram [] (pages := 65537)) .invalidEntry

-- Locals, calls, and shared mutable instance state.
#eval check "i64 local starts at zero" (program [lget 0] (locals := [.i64])) (r64 0)
#eval check "local.set pops value" (program [c64 17, lset 0, lget 0] (locals := [.i64])) (r64 17)
#eval check "local.tee retains value" (program [
  c64 17, unary (.localTee 0), lget 0, i64 .add] (locals := [.i64])) (r64 34)
#eval check "local.set rejects a changed type" (program [c32 17, lset 0, lget 0] (locals := [.i64])) .stuck
#eval check "invalid local index is stuck" (program [lget 0]) .stuck
#eval check "direct calls bind parameters in source order" (program [
  c64 10, c64 3, .call 1] (rest := [⟨[.i64, .i64], [], some .i64, [lget 0, lget 1, i64 .sub]⟩])) (r64 7)
#eval check "caller retains locals and operands" (program [
  c64 4, lset 0, c64 3, .call 1, lget 0, i64 .add, i64 .add] (locals := [.i64])
  (rest := [⟨[], [.i64], some .i64, [c64 8, lset 0, lget 0, .ret]⟩])) (r64 15)
#eval check "call with no result preserves caller operands" (program [
  c64 28, .call 1] (rest := [⟨[], [], none, []⟩])) (r64 28)
#eval check "call underflow is stuck" (program [
  .call 1] (rest := [⟨[.i64], [], some .i64, [lget 0]⟩])) .stuck
#eval check "call type mismatch is stuck" (program [
  c32 0, .call 1] (rest := [⟨[.i64], [], some .i64, [lget 0]⟩])) .stuck
#eval check "invalid function index is stuck" (program [.call 1]) .stuck
#eval check "call does not see caller stack" (program [
  c64 5, .call 1] (rest := [⟨[], [], some .i64, [unary .drop, c64 8]⟩])) .stuck
#eval check "callee memory effects persist" (program [
  .call 1, c32 0, load64 0] (rest := [⟨[], [], none, [c32 0, c64 16, store64 0]⟩])
  (memory := some ⟨1, ByteArray.empty⟩)) (r64 16)
#eval check "callee trap aborts invocation" (program [
  .call 1, c64 3] (rest := [⟨[], [], none, [unary .unreachable]⟩])) (.trapped .unreachable)
#eval check "mutable i32 global shared across calls" (program [
  c32 4, gset 0, .call 1, gget 0] (some .i32)
  (rest := [⟨[], [], none, [gget 0, c32 8, i32 .add, gset 0]⟩])
  (globals := [⟨.i32 0, true⟩])) (r32 12)
#eval check "immutable global rejects global.set" (program [
  c64 2, gset 0, gget 0] (globals := [⟨.i64 3, false⟩])) .stuck
#eval check "global.set rejects a changed type" (program [
  c32 2, gset 0, gget 0] (globals := [⟨.i64 3, true⟩])) .stuck
#eval check "invalid global index is stuck" (program [gget 0]) .stuck
#eval check "recursive calls use fresh activations" (program [c64 5, .call 1] (rest := [
  ⟨[.i64], [], some .i64, [lget 0, unary (.eqz .i64),
    .ite (some .i64) [c64 1] [lget 0, lget 0, c64 1, i64 .sub, .call 1, i64 .mul]]⟩])) (r64 120)
#eval check "entry argument is bound" ⟨[⟨[.i64], [], some .i64, [lget 0]⟩], [⟨"main", 0⟩], [], none⟩
  (r64 8) [.i64 8]
#eval check "wrong entry argument type" ⟨[⟨[.i64], [], some .i64, [lget 0]⟩], [⟨"main", 0⟩], [], none⟩
  .invalidEntry [.i32 8]

-- Host export names select a function index and do not affect internal calls.
private def hostModule : Program :=
  { functions := [
      ⟨[], [], some .i64, [c64 7]⟩,
      ⟨[.i64], [], some .i64, [lget 0, .call 0, i64 .add]⟩]
    exports := [⟨"sum", 1⟩, ⟨"alias", 1⟩] }

#eval check "named export reaches nonzero index and returns the full i64" hostModule
  (r64 18446744073709551615) [.i64 18446744073709551608] (exportName := "sum")
#eval check "two distinct export names may select the same function" hostModule
  (r64 9) [.i64 2] (exportName := "alias")
#eval check "missing export fails" hostModule .invalidEntry (exportName := "missing")
#eval check "host cannot invoke a private function by numeric index" hostModule
  .invalidEntry (exportName := "0")
#eval check "private module functions do not imply a main export" { hostModule with exports := [] }
  .invalidEntry
#eval check "named export rejects wrong argument type" hostModule
  .invalidEntry [.i32 2] (exportName := "sum")
#eval check "named export rejects wrong argument count" hostModule
  .invalidEntry (exportName := "sum")
#eval check "duplicate export names are rejected" { hostModule with exports := [⟨"main", 0⟩, ⟨"main", 1⟩] }
  .invalidEntry
#eval check "out-of-range export index is rejected" { hostModule with exports := [⟨"main", 2⟩] }
  .invalidEntry

end Wasm.SpecEval

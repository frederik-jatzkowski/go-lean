import internal.passes.cminor2wasm.lean.ExpressionCode

namespace CminorToWasm

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

structure ExprEnv (bases : Bases) (mem : Mem) (src : Cminor.Activation)
    (ctx : «context») (locals : List Wasm.Value) (store : Wasm.Store) : Prop where
  vars : ∀ id v, Imp.get src.env id = some v →
    ∃ index value, ctx.«field:Locals»[ClightToCminor.encodeId id]? = some index ∧
      locals[index.toNat]? = some value ∧ Represents bases v value
  base : ∃ addr, bases src.stackBlock = some addr ∧ addr < 2 ^ 32 ∧
    locals[ctx.«field:StackBase».toNat]? = some (.i32 (BitVec.ofNat 32 addr))
  memory : ∃ bytes, store.memory = some bytes ∧ bytes.size ≤ 2 ^ 32 ∧ MemoryAgrees bases mem bytes

def exprState (f : Wasm.Frame) (cs : List Wasm.Frame) (st : Wasm.Store)
    (code : List Wasm.Instr) (stack : List Wasm.Value) : Wasm.State :=
  .run { f with code, stack } cs st

private theorem primitive {p : Wasm.Program} {f cs st op code stack next}
    (h : Wasm.prim op f.locals st stack = some (.ok (next, f.locals, st))) :
    Runs (Wasm.Step p) (exprState f cs st (.plain op :: code) stack) []
      (exprState f cs st code next) := by
  exact runs_plain (f := {f with stack}) h (.refl _)

private theorem loadWord_target {bases : Bases} {mem : Mem} {bytes : ByteArray}
    {block offset base : Nat} {n : Word}
    (agrees : MemoryAgrees bases mem bytes) (size : bytes.size ≤ 2 ^ 32)
    (address : bases block = some base) (loaded : loadWord mem (.Vptr block offset) = some (.Vint n)) :
    base + offset < 2 ^ 32 ∧ Wasm.readMemory .i64 bytes (base + offset) = .ok (.i64 n) := by
  obtain ⟨word, read, value⟩ := Option.bind_eq_some_iff.mp loaded
  have nEq : BitVec.ofNat 64 word = n := by simpa using value
  have parts := (loadBytes_spec read).2
  have first := agrees block base offset (UInt8.ofNat (word / 256 ^ 0)) address (by
    simpa only [Nat.add_zero] using parts 0 (by decide))
  have inBounds : base + offset < bytes.size := (getElem?_eq_some_iff.mp first).choose
  refine ⟨Nat.lt_of_lt_of_le inBounds size, ?_⟩
  have same := loadBytes_congr (left := mem.load block) (right := fun i => bytes[i]?)
    (a := offset) (b := base + offset) (count := 8) (fun i hi => by
      rw [parts i hi]
      have targetByte := agrees block base (offset + i) _ address (parts i hi)
      simpa only [Nat.add_assoc] using targetByte.symm)
  simp only [Wasm.readMemory, Wasm.Ty.bytes, ← same, read, Wasm.Ty.int, nEq]

private theorem run_literal (p : Wasm.Program) (f : Wasm.Frame) (cs : List Wasm.Frame)
    (st : Wasm.Store) (ctx : «context») (n : Word) (tail : List Wasm.Instr) (stack : List Wasm.Value) :
    Runs (Wasm.Step p) (exprState f cs st (exprCode ctx (.int n) ++ tail) stack) []
      (exprState f cs st tail (.i64 n :: stack)) := by
  rw [exprCode_int]
  exact primitive rfl

private theorem run_local {p : Wasm.Program} {f cs st ctx id index value tail stack}
    (lookup : ctx.«field:Locals»[ClightToCminor.encodeId id]? = some index)
    (localValue : f.locals[index.toNat]? = some value) :
    Runs (Wasm.Step p) (exprState f cs st (exprCode ctx (.var id) ++ tail) stack) []
      (exprState f cs st tail (value :: stack)) := by
  rw [exprCode_var ctx id index lookup]
  exact primitive (by simp [Wasm.prim, localValue])

private theorem run_address {p : Wasm.Program} {f cs st ctx base offset tail stack}
    (fits : base < 2 ^ 32)
    (lookup : f.locals[ctx.«field:StackBase».toNat]? = some (.i32 (BitVec.ofNat 32 base))) :
    Runs (Wasm.Step p) (exprState f cs st (exprCode ctx (.addr offset) ++ tail) stack) []
      (exprState f cs st tail (.i64 (BitVec.ofNat 64 (base + offset)) :: stack)) := by
  rw [exprCode_addr]
  have widened : (BitVec.ofNat 32 base).toNat = base := by simp [Nat.mod_eq_of_lt fits]
  have get : Wasm.prim (.localGet ctx.«field:StackBase».toNat) f.locals st stack =
      some (.ok (.i32 (BitVec.ofNat 32 base) :: stack, f.locals, st)) := by
    simp [Wasm.prim, lookup]
  apply runs_plain (f := {f with stack}) get
  apply runs_plain (f := {f with stack := .i32 (BitVec.ofNat 32 base) :: stack})
    (stack := .i64 (BitVec.ofNat 64 base) :: stack) (locals := f.locals) (st' := st)
  · simp [Wasm.prim, widened]
  apply runs_plain (f := {f with stack := .i64 (BitVec.ofNat 64 base) :: stack}) rfl
  apply primitive
  simp [Wasm.prim, Wasm.binResult, Imp.apply, BitVec.ofNat_add, Except.map]

private theorem run_load_tail {p : Wasm.Program} {f cs st tail stack bytes base offset n}
    (present : st.memory = some bytes) (fits : base + offset < 2 ^ 32)
    (loaded : Wasm.readMemory .i64 bytes (base + offset) = .ok (.i64 n)) :
    Runs (Wasm.Step p)
      (exprState f cs st (.plain (.convert .wrapI64) :: .plain (.load .i64 0) :: tail)
        (.i64 (BitVec.ofNat 64 (base + offset)) :: stack)) []
      (exprState f cs st tail (.i64 n :: stack)) := by
  apply runs_plain (f := {f with stack := .i64 (BitVec.ofNat 64 (base + offset)) :: stack}) rfl
  apply primitive
  have modulus : (base + offset) % 4294967296 = base + offset := Nat.mod_eq_of_lt fits
  simp [Wasm.prim, present, modulus, loaded, Except.map]

/-- Successful Cminor evaluation is realized by the generated Wasm expression
code. The invariant supplies current local values and live memory bytes. -/
theorem expression_runs {p : Wasm.Program} {bases : Bases} {mem : Mem}
    {src : Cminor.Activation} {ctx : «context»} {f cs st}
    (agreement : ExprEnv bases mem src ctx f.locals st) (e : Cminor.Expr) {result : Value}
    (evaluated : Cminor.eval mem src e = some result) (tail : List Wasm.Instr)
    (stack : List Wasm.Value) :
    ∃ repr, Represents bases result repr ∧
      Runs (Wasm.Step p) (exprState f cs st (exprCode ctx e ++ tail) stack) []
        (exprState f cs st tail (repr :: stack)) := by
  induction e generalizing result tail stack with
  | int n =>
    change some (.Vint n) = some result at evaluated
    cases evaluated
    exact ⟨.i64 n, .word n, run_literal p f cs st ctx n tail stack⟩
  | var id =>
    have looked : Imp.get src.env id = some result := by
      cases h : Imp.get src.env id with
      | none => simp [Cminor.eval, Imp.eval, h] at evaluated
      | some v =>
        cases v <;> simp [Cminor.eval, Imp.eval, h] at evaluated
        all_goals exact congrArg some evaluated
    obtain ⟨index, repr, available, localValue, related⟩ := agreement.vars id result looked
    exact ⟨repr, related, run_local available localValue⟩
  | addr offset =>
    change some (.Vptr src.stackBlock offset) = some result at evaluated
    cases evaluated
    obtain ⟨base, mapped, fits, localValue⟩ := agreement.base
    exact ⟨.i64 (BitVec.ofNat 64 (base + offset)), .pointer mapped, run_address fits localValue⟩
  | offset a d runA runD =>
    change (Cminor.eval mem src a).bind (fun v => match v with
      | .Vptr b off => (Cminor.eval mem src d).bind (fun displacement => match displacement with
        | .Vint n => if (off : Int) + n.toInt < 0 then none else some (.Vptr b ((off : Int) + n.toInt).toNat)
        | _ => none)
      | _ => none) = some result at evaluated
    cases aEval : Cminor.eval mem src a with
    | none => simp [aEval] at evaluated
    | some addr =>
      cases addr with
      | Vint | Vundef => simp [aEval] at evaluated
      | Vptr block offset =>
        cases dEval : Cminor.eval mem src d with
        | none => simp [aEval, dEval] at evaluated
        | some disp =>
          cases disp with
          | Vptr | Vundef => simp [aEval, dEval] at evaluated
          | Vint n =>
            by_cases nonnegative : 0 ≤ (offset : Int) + n.toInt
            · have same : result = .Vptr block ((offset : Int) + n.toInt).toNat := by
                simpa [aEval, dEval, Int.not_lt.mpr nonnegative] using evaluated.symm
              subst result
              rw [exprCode_offset]
              simp only [List.append_assoc]
              obtain ⟨v, represented, ranA⟩ := runA aEval
                (exprCode ctx d ++ .plain (.bin .i64 .add) :: tail) stack
              cases represented with
              | pointer mapped =>
                rename_i base
                obtain ⟨w, represented, ranD⟩ := runD dEval (.plain (.bin .i64 .add) :: tail) (_ :: stack)
                cases represented
                refine ⟨_, .pointer mapped, ranA.append (ranD.append (primitive ?_))⟩
                simp [Wasm.prim, Wasm.binResult, Imp.apply, Except.map, pointer_offset base offset n nonnegative]
            · have negative : (offset : Int) + n.toInt < 0 := by omega
              simp [aEval, dEval, negative] at evaluated
  | load address runAddr =>
    obtain ⟨addr, aEval, load⟩ := Option.bind_eq_some_iff.mp evaluated
    cases addr with
    | Vint | Vundef => simp [loadWord] at load
    | Vptr b offset =>
      obtain ⟨n, eq⟩ : ∃ n, result = .Vint n := by
        obtain ⟨word, _, v⟩ := Option.bind_eq_some_iff.mp load
        exact ⟨BitVec.ofNat 64 word, by simpa using v.symm⟩
      subst result
      rw [exprCode_load]
      simp only [List.append_assoc]
      obtain ⟨v, represents, ran⟩ := runAddr aEval
        (.plain (.convert .wrapI64) :: .plain (.load .i64 0) :: tail) stack
      cases represents with
      | pointer mapped =>
        obtain ⟨bytes, present, size, memAgrees⟩ := agreement.memory
        obtain ⟨fits, read⟩ := loadWord_target memAgrees size mapped load
        exact ⟨.i64 n, .word n, ran.append (run_load_tail present fits read)⟩
  | bin op left right runLeft runRight =>
    change (Cminor.eval mem src left).bind (fun v => match v with
      | .Vint a => (Cminor.eval mem src right).bind (fun w => match w with
        | .Vint b => (Imp.apply op a b).bind (fun value => some (.Vint value))
        | _ => none)
      | _ => none) = some result at evaluated
    cases xEval : Cminor.eval mem src left with
    | none => simp [xEval] at evaluated
    | some x =>
      cases x with
      | Vptr | Vundef => simp [xEval] at evaluated
      | Vint x =>
        cases yEval : Cminor.eval mem src right with
        | none => simp [xEval, yEval] at evaluated
        | some y =>
          cases y with
          | Vptr | Vundef => simp [xEval, yEval] at evaluated
          | Vint y =>
            obtain ⟨n, applied, value⟩ := Option.bind_eq_some_iff.mp
              (show (Imp.apply op x y).bind (fun n => some (.Vint n)) = some result by
                simpa [xEval, yEval] using evaluated)
            cases value
            rw [exprCode_bin]
            simp only [List.append_assoc]
            obtain ⟨a, aRel, ranLeft⟩ := runLeft xEval
              (exprCode ctx right ++ (decodeCode («emitBinary» (ClightToCminor.encodeBinop op)) ++ tail)) stack
            cases aRel
            obtain ⟨b, bRel, ranRight⟩ := runRight yEval
              (decodeCode («emitBinary» (ClightToCminor.encodeBinop op)) ++ tail) (.i64 x :: stack)
            cases bRel
            obtain ⟨_, _, _, first, rest, trace⟩ := binary_runs (p := p) applied {f with stack} tail cs st
            exact ⟨.i64 n, .word n, ranLeft.append (ranRight.append (trace ▸ Runs.next first rest))⟩

end CminorToWasm

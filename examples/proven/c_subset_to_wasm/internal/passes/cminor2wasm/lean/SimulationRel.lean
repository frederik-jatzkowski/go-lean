import internal.passes.cminor2wasm.lean.CallReturn
import internal.passes.cminor2wasm.lean.FrameAgreement
import internal.passes.cminor2wasm.lean.Conditionals
import internal.passes.cminor2wasm.lean.Store
import internal.passes.cminor2wasm.lean.Initial

namespace CminorToWasm

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

def runtimeStore (top : Nat) (bytes : ByteArray) : Wasm.Store :=
  ⟨[⟨.i32 (BitVec.ofNat 32 top), true⟩], some bytes⟩

structure ModuleMatch (p : Cminor.Program) (q : Wasm.Program) (table : FunctionTable)
    (budget : Nat) : Prop where
  budget_small : budget < 2 ^ 32
  representable : Contracts.Wasm32Representable p
  functions : q.functions =
    decodeFunction «clearFrame» :: p.functions.map (fun f =>
      decodeFunction («emitFunction» (IR.encodeFunction f) table (UInt64.ofNat budget)))
  resolve : ∀ id, table.get? (ClightToCminor.encodeId id) =
    p.functions[id]?.map (fun f => ⟨UInt64.ofNat (id + 1), UInt64.ofNat f.params.length⟩)

structure FrameMatch (p : Cminor.Program) (table : FunctionTable) (bases : Bases)
    (src : Cminor.Activation) (tgt : Wasm.Frame) (base : Nat) (fn : Cminor.Function)
    (kinds : List Bool) (tail : List Wasm.Instr) : Prop where
  member : fn ∈ p.functions
  stackSize : src.stackBytes = fn.stackSize
  localValues : LocalsMatch bases fn src.env tgt.locals (BitVec.ofNat 32 base)
  control : Continuation (functionContext fn table) (Contracts.wasmLabelDepth fn.body)
    src.kont kinds tail tgt.labels
  room : kinds.length + Contracts.wasmLabelDepth src.code ≤ Contracts.wasmLabelDepth fn.body
  stack : tgt.stack = []
  result : tgt.result = some .i64

inductive CallersMatch (p : Cminor.Program) (table : FunctionTable) :
    List Cminor.Caller → List Wasm.Frame → List (BlockID × Nat) → Nat → Bases → Prop where
  | nil : CallersMatch p table [] [] [] 0 (fun _ => none)
  | cons {c cs tgt ts frames base prior fn kinds tail}
      (older : CallersMatch p table cs ts frames base prior)
      (fresh : prior c.frame.stackBlock = none)
      (active : FrameMatch p table (extendBases prior c.frame.stackBlock base) c.frame tgt base fn kinds tail)
      (skip : c.frame.code = .skip)
      (code : tgt.code = variableSet (withLabels (functionContext fn table) kinds) c.dst ++ tail) :
      CallersMatch p table (c :: cs) (tgt :: ts)
        (frames ++ [(c.frame.stackBlock, c.frame.stackBytes)]) (base + c.frame.stackBytes)
        (extendBases prior c.frame.stackBlock base)

structure LiveMemory (bases : Bases) (frames : List (BlockID × Nat)) (top budget : Nat)
    (mem : Mem) (bytes : ByteArray) : Prop where
  wf : Mem.WellFormed mem
  layout : StackLayout 0 frames top bases
  sizes : FrameSizes frames bases mem
  agrees : MemoryAgrees bases mem bytes
  capacity : budget ≤ bytes.size
  wasmSize : bytes.size ≤ 2 ^ 32
  aligned : bytes.size % 4 = 0

inductive Canonical (p : Cminor.Program) (table : FunctionTable) (budget : Nat) :
    Nat → Cminor.State → Wasm.State → Prop where
  | run {src tgt cs ts mem bytes frames base prior fn kinds tail}
      (callers : CallersMatch p table cs ts frames base prior)
      (fresh : prior src.stackBlock = none)
      (frame : FrameMatch p table (extendBases prior src.stackBlock base) src tgt base fn kinds tail)
      (code : tgt.code = stmtCode (functionContext fn table) kinds src.code ++ tail)
      (memory : LiveMemory (extendBases prior src.stackBlock base)
        (frames ++ [(src.stackBlock, src.stackBytes)]) (base + src.stackBytes) budget mem bytes) :
      Canonical p table budget (rank src.code src.kont) (.run src cs mem)
        (.run tgt ts (runtimeStore (base + src.stackBytes) bytes))
  | done {n mem st} : Canonical p table budget 0 (.done n mem) (.done (some (.i64 n)) st)

def SimMatch (p : Cminor.Program) (q : Wasm.Program) (budget : Nat)
    (start : Cminor.State) (index : Nat) (s : Cminor.State) (t : Wasm.State) : Prop :=
  ∃ table mid, ModuleMatch p q table budget ∧ Runs (Cminor.Step p) start [] s ∧
    Runs (Wasm.Step q) t [] mid ∧ Canonical p table budget index s mid

theorem CallersMatch.usage {p table cs ts frames base prior}
    (callers : CallersMatch p table cs ts frames base prior) :
    base = (cs.map (·.frame.stackBytes)).sum := by
  induction callers with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih, Nat.add_comm]

theorem CallersMatch.layout {p table cs ts frames base prior}
    (callers : CallersMatch p table cs ts frames base prior) :
    StackLayout 0 frames base prior := by
  induction callers with
  | nil => exact .nil
  | cons older fresh _ _ _ ih => exact ih.push _ _ fresh

theorem FrameMatch.expressions {p q table budget prior src tgt base fn kinds tail mem bytes}
    (mod : ModuleMatch p q table budget)
    (frame : FrameMatch p table (extendBases prior src.stackBlock base) src tgt base fn kinds tail)
    (baseSmall : base < 2 ^ 32) (memory : MemoryAgrees (extendBases prior src.stackBlock base) mem bytes)
    (wasmSize : bytes.size ≤ 2 ^ 32) (top : Nat) :
    ExprEnv (extendBases prior src.stackBlock base) mem src (withLabels (functionContext fn table) kinds)
      tgt.locals (runtimeStore top bytes) := by
  have bound := (mod.representable.2 fn frame.member).1
  refine ⟨?_, ⟨base, by simp [extendBases], baseSmall, locals_saved_base frame.localValues bound table⟩,
    ⟨bytes, rfl, wasmSize, memory⟩⟩
  intro id v read
  exact locals_lookup frame.localValues bound read table

theorem positive_of_ne {S : Type} {step : S → Trace → S → Prop} {s t : S} {trace : Trace}
    (runs : Runs step s trace t) (different : s ≠ t) : Positive step s trace t := by
  cases runs with
  | refl => exact (different rfl).elim
  | next moved tail => exact ⟨_, _, _, moved, tail, rfl⟩

def WasmProgress (p : Cminor.Program) (q : Wasm.Program) (table : FunctionTable)
    (budget index : Nat) (source : Cminor.State) (target : Wasm.State) : Prop :=
  (∃ nextIndex next, Positive (Wasm.Step q) target [] next ∧
    Canonical p table budget nextIndex source next) ∨
  (∃ nextIndex, nextIndex < index ∧ Canonical p table budget nextIndex source target)

end CminorToWasm

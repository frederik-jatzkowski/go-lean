import internal.passes.cminor2wasm.lean.SimulationRel

namespace CminorToWasm

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

private theorem run_return_instructions {p q table budget f tgt ts mem bytes base prior fn kinds tail}
    (m : ModuleMatch p q table budget) (e : Cminor.Expr) (n : Word)
    (evaluated : Cminor.eval mem f e = some (.Vint n))
    (frame : FrameMatch p table (extendBases prior f.stackBlock base) f tgt base fn kinds tail)
    (code : tgt.code = stmtCode (functionContext fn table) kinds (.ret e) ++ tail)
    (memory : MemoryAgrees (extendBases prior f.stackBlock base) mem bytes)
    (wasmSize : bytes.size ≤ 2 ^ 32) (bounded : base + f.stackBytes ≤ budget) :
    Runs (Wasm.Step q) (.run tgt ts (runtimeStore (base + f.stackBytes) bytes)) []
      (Wasm.finish [.i64 n] ts (runtimeStore base bytes)) := by
  have baseSmall := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) bounded) m.budget_small
  have agreement := frame.expressions m baseSmall memory wasmSize (base + f.stackBytes)
  have saved := locals_saved_base frame.localValues (m.representable.2 fn frame.member).1 table
  have runs := return_runs (p := q) (cs := ts) kinds bytes (BitVec.ofNat 32 (base + f.stackBytes))
    (BitVec.ofNat 32 base) agreement saved frame.result e evaluated tail
  have before : tgt = { tgt with code := stmtCode (functionContext fn table) kinds (.ret e) ++ tail, stack := [] } := by
    cases tgt
    simp at *
    exact ⟨frame.stack, code⟩
  change Runs (Wasm.Step q) (.run { tgt with code := stmtCode (functionContext fn table) kinds (.ret e) ++ tail, stack := [] } ts (runtimeStore (base + f.stackBytes) bytes)) [] _ at runs
  rwa [← before] at runs

theorem finish_progress {p q table budget f tgt ts mem bytes frames base prior fn kinds tail e n}
    (m : ModuleMatch p q table budget)
    (callers : CallersMatch p table [] ts frames base prior)
    (frame : FrameMatch p table (extendBases prior f.stackBlock base)
      {f with code := .ret e} tgt base fn kinds tail)
    (code : tgt.code = stmtCode (functionContext fn table) kinds (.ret e) ++ tail)
    (memory : LiveMemory (extendBases prior f.stackBlock base)
      (frames ++ [(f.stackBlock, f.stackBytes)]) (base + f.stackBytes) budget mem bytes)
    (bounded : base + f.stackBytes ≤ budget) (evaluated : Cminor.eval mem f e = some (.Vint n)) :
    WasmProgress p q table budget (rank (.ret e) f.kont) (.done n mem)
      (.run tgt ts (runtimeStore (base + f.stackBytes) bytes)) := by
  cases callers
  have runs := run_return_instructions m e n
    (f := {f with code := .ret e}) (ts := []) evaluated frame code memory.agrees memory.wasmSize bounded
  exact .inl ⟨0, _, positive_of_ne runs (by intro eq; cases eq), .done⟩

theorem return_progress {p q table budget f tgt cs ts mem bytes frames base prior fn kinds tail e n dst caller env}
    (m : ModuleMatch p q table budget)
    (callers : CallersMatch p table (⟨dst, caller⟩ :: cs) ts frames base prior)
    (fresh : prior f.stackBlock = none)
    (frame : FrameMatch p table (extendBases prior f.stackBlock base)
      {f with code := .ret e} tgt base fn kinds tail)
    (code : tgt.code = stmtCode (functionContext fn table) kinds (.ret e) ++ tail)
    (memory : LiveMemory (extendBases prior f.stackBlock base)
      (frames ++ [(f.stackBlock, f.stackBytes)]) (base + f.stackBytes) budget mem bytes)
    (bounded : base + f.stackBytes ≤ budget) (evaluated : Cminor.eval mem f e = some (.Vint n))
    (set : Imp.set caller.env dst (.Vint n) = some env) :
    WasmProgress p q table budget (rank (.ret e) f.kont) (.run {caller with env} cs mem)
      (.run tgt ts (runtimeStore (base + f.stackBytes) bytes)) := by
  cases callers with
  | @cons _ _ callerTarget rest olderFrames callerBase older callerFn callerKinds callerTail olderCallers callerFresh callerFrame skipped callerCode =>
    have ran := run_return_instructions m e n
      (f := {f with code := .ret e}) (ts := callerTarget :: rest) evaluated frame code memory.agrees
      memory.wasmSize bounded
    have limits := (m.representable.2 callerFn callerFrame.member).1
    obtain ⟨index, locals, found, changed, updated⟩ := set_locals_match callerFrame.localValues
      limits set (.word n) table
    let dest := { callerTarget with locals, stack := [], code := callerTail }
    let st := runtimeStore (callerBase + caller.stackBytes) bytes
    have setStep : Wasm.Step q (Wasm.finish [.i64 n] (callerTarget :: rest) st) []
        (.run dest rest st) := by
      have step := set_runs (p := q) (ctx := withLabels (functionContext callerFn table) callerKinds)
        (f := callerTarget) (cs := rest) (st := st) found changed callerTail
      simpa [Wasm.finish, callerCode, callerFrame.stack, exprState] using step
    refine .inl ⟨rank caller.code caller.kont, .run dest rest st, ?_, ?_⟩
    · apply positive_of_ne (append_runs ran (.next setStep (.refl _)))
      intro eq
      have count := congrArg (fun s => match s with | .run _ cs _ => cs.length | _ => 0) eq
      simp at count
    · obtain ⟨sizes, agrees⟩ := frameAgreement_pop fresh memory.sizes memory.agrees
      refine .run (src := {caller with env}) (tgt := dest) olderCallers callerFresh
        ⟨callerFrame.member, callerFrame.stackSize, updated, callerFrame.control, callerFrame.room, rfl,
          callerFrame.result⟩ ?_ ⟨memory.wf, olderCallers.layout.push _ _ callerFresh, sizes, agrees,
            memory.capacity, memory.wasmSize, memory.aligned⟩
      change caller.code = .skip at skipped
      simp [dest, skipped, stmtCode_skip]

end CminorToWasm

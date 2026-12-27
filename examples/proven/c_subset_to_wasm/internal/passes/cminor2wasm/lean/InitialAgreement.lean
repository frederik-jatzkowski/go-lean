import internal.passes.cminor2wasm.lean.SimulationRel
import internal.passes.cminor2wasm.lean.FrameEntry

namespace CminorToWasm

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

private theorem initialArgs (bases : Bases) (args : List Word) :
    RepresentsArgs bases (args.map Value.Vint) (args.map Wasm.Value.i64) := by
  induction args with
  | nil => exact .nil
  | cons n args ih => exact .cons (.word n) ih

private theorem pages_ready (target : Wasm.Program) (budget : UInt64) (bound : budget.toNat ≤ 2 ^ 32)
    (memory : target.memory = some ⟨(«pages» budget).toNat, ByteArray.empty⟩) :
    ∃ bytes, Wasm.initialStore target = some ⟨target.globals, some bytes⟩ ∧
      budget.toNat ≤ bytes.size ∧ bytes.size ≤ 2 ^ 32 ∧ bytes.size % 4 = 0 := by
  obtain ⟨valid, covers⟩ := pages_cover budget bound
  let size := («pages» budget).toNat * Wasm.pageSize
  refine ⟨⟨Array.replicate size 0⟩, ?_, ?_⟩
  · have noOverflow : ¬65536 < («pages» budget).toNat := Nat.not_lt_of_ge valid
    simp [Wasm.initialStore, memory, noOverflow, size]
  · change budget.toNat ≤ (Array.replicate size (0 : UInt8)).size ∧ _ ∧ _
    simp only [ByteArray.size, Array.size_replicate]
    unfold size Wasm.pageSize
    change budget.toNat ≤ («pages» budget).toNat * 65536 ∧ _ ∧ _
    change budget.toNat ≤ («pages» budget).toNat * 65536 at covers
    omega

private theorem initial_shape {p : Cminor.Program} {args : List Word} {start : Cminor.State}
    (initial : Cminor.initial p args = some start) :
    ∃ fn env, p.functions[p.entry]? = some fn ∧
      Imp.bindLocals fn.params fn.locals (args.map Value.Vint) = some env ∧
      start = .run ⟨env, (Mem.empty.alloc fn.stackSize).1, fn.stackSize, fn.body, []⟩ []
        (Mem.empty.alloc fn.stackSize).2 := by
  unfold Cminor.initial at initial
  obtain ⟨fn, found, next⟩ := Option.bind_eq_some_iff.mp initial
  unfold Cminor.enter at next
  obtain ⟨env, bound, finished⟩ := Option.bind_eq_some_iff.mp
    (show (Imp.bindLocals fn.params fn.locals (args.map Value.Vint)).bind _ = some start from
      by simpa [Option.bind_assoc] using next)
  exact ⟨fn, env, found, bound, (Option.some.inj finished).symm⟩

/-- The named host invocation reaches the canonical simulation state by
executing the generated function prologue. -/
theorem initial_simMatch {budget : Nat} {name : String} {p : Cminor.Program}
    {args : List Word} {start : Cminor.State} (small : budget < 2 ^ 32)
    (representable : Contracts.Wasm32Representable p) (initial : Cminor.initial p args = some start)
    (bounded : Bounded (Cminor.Step p) Cminor.stackUsage budget start) :
    ∃ target f next index, lower budget name p = some target ∧
      Wasm.exportedFunction target name = some f ∧ f.result = some .i64 ∧
      Wasm.hostInvoke target name (args.map Wasm.Value.i64) = some next ∧
      SimMatch p target budget start index start next := by
  obtain ⟨fn, env, found, bound, shape⟩ := initial_shape initial
  subst start
  have fits : fn.stackSize ≤ budget := by
    simpa [Cminor.stackUsage] using bounded [] _ (.refl _)
  have budgetWide : budget < 2 ^ 64 := by omega
  have sizeSmall : fn.stackSize < 2 ^ 32 := by omega
  have sizeWide : fn.stackSize < 2 ^ 64 := by omega
  have budgetNat : (UInt64.ofNat budget).toNat = budget := by simp [Nat.mod_eq_of_lt budgetWide]
  have sizeNat : (UInt64.ofNat fn.stackSize).toNat = fn.stackSize := by simp [Nat.mod_eq_of_lt sizeWide]
  obtain ⟨target, table, lowered, functions, exports, globals, memory, resolve⟩ :=
    lower_shape p budget name small representable.1 found
  let f := decodeFunction («emitFunction» (IR.encodeFunction fn) table (UInt64.ofNat budget))
  have indexed : target.functions[p.entry + 1]? = some f := by simp [functions, found, f]
  have exported : Wasm.exportedFunction target name = some f := by
    have inRange : p.entry + 1 < target.functions.length := (List.getElem?_eq_some_iff.mp indexed).choose
    have singleton : [name].eraseDups = [name] := rfl
    simp [Wasm.exportedFunction, exports, inRange, singleton]
    simpa [inRange] using indexed
  obtain ⟨params, locals, result⟩ := emitted_signature fn table (UInt64.ofNat budget)
  obtain ⟨arity, _, _⟩ := bindLocals_shape bound
  have argsLen : args.length = fn.params.length := by simpa using arity.symm
  have types := (initialArgs (fun _ => none) args).types
  have typed : (args.map Wasm.Value.i64).map Wasm.Value.ty = f.params := by
    simpa [argsLen, params, f] using types
  obtain ⟨bytes, instantiated, capacity, wasmSize, aligned⟩ :=
    pages_ready target (UInt64.ofNat budget) (by rw [budgetNat]; omega) memory
  have storeReady : Wasm.initialStore target = some (runtimeStore 0 bytes) := by
    simpa [runtimeStore, globals] using instantiated
  let before : Wasm.Frame :=
    ⟨args.map Wasm.Value.i64 ++ f.locals.map (·.int 0), [], f.body,
      [⟨f.result, [], [], none⟩], f.result⟩
  have invoke : Wasm.hostInvoke target name (args.map Wasm.Value.i64) =
      some (.run before [] (runtimeStore 0 bytes)) := by
    simp [Wasm.hostInvoke, Wasm.enter, exported, typed, storeReady, before]
  let currentBases := extendBases (fun _ => none) (Mem.empty.alloc fn.stackSize).1 0
  have localMatch : LocalsMatch currentBases fn env before.locals (.ofNat 32 0) := by
    have h := bindLocals_match bound (initialArgs currentBases args) (.ofNat 32 0)
    simpa [before, f, locals, List.map_append, List.map_replicate, List.append_assoc, Wasm.Ty.int] using h
  let slot := (functionContext fn table).«field:StackBase»
  have saved := locals_saved_base localMatch (representable.2 fn (List.mem_of_getElem? found)).1 table
  have unchanged : before.locals.set slot.toNat (.i32 0) = before.locals := by
    obtain ⟨indexValid, equal⟩ := List.getElem?_eq_some_iff.mp saved
    change before.locals.set ((functionContext fn table).«field:StackBase».toNat) (.i32 0#32) = before.locals
    rw [← equal, List.set_getElem_self indexValid]
  let tail := stmtCode (functionContext fn table) [] fn.body ++ [.plain .unreachable]
  have body : f.body = decodeCode («growFrame» slot (UInt64.ofNat fn.stackSize) (UInt64.ofNat budget)) ++ tail := by
    have fitsWord : UInt64.ofNat (min fn.stackSize (2 ^ 32)) ≤ UInt64.ofNat budget := by
      rw [UInt64.le_iff_toNat_le, Nat.min_eq_left (Nat.le_of_lt sizeSmall), sizeNat, budgetNat]
      exact fits
    simpa [f, tail, stmtCode, withLabels, functionContext, slot, List.append_assoc,
      Nat.min_eq_left (Nat.le_of_lt sizeSmall)] using emitted_body table (UInt64.ofNat budget) fitsWord
  have helper : target.functions[0]? = some (decodeFunction «clearFrame») := by simp [functions]
  obtain ⟨afterBytes, newSize, cleared, prologue⟩ := growFrame_runs target before [] tail bytes 0 0
    slot (UInt64.ofNat fn.stackSize) (UInt64.ofNat budget) saved
    (by simpa [sizeNat, budgetNat] using fits) (by simpa [budgetNat] using small) capacity aligned helper
  let after := {before with code := tail}
  have reached : Runs (Wasm.Step target) (.run before [] (runtimeStore 0 bytes)) []
      (.run after [] (runtimeStore fn.stackSize afterBytes)) := by
    have beforeCode : { before with code := f.body } = before := rfl
    rw [← body, beforeCode, unchanged] at prologue
    have topEq : BitVec.ofNat 32 ((0 : BitVec 32).toNat + (UInt64.ofNat fn.stackSize).toNat) =
        BitVec.ofNat 32 fn.stackSize := by
      rw [sizeNat]
      change BitVec.ofNat 32 (0 + fn.stackSize) = _
      rw [Nat.zero_add]
    rw [topEq] at prologue
    exact prologue
  have clearInterval : ∀ i, afterBytes[i]? =
      if 0 ≤ i ∧ i < 0 + fn.stackSize then some 0 else bytes[i]? := by
    simpa [sizeNat, Nat.mod_eq_of_lt sizeSmall] using cleared
  have initialAgree : MemoryAgrees (fun _ => none) Mem.empty bytes := by simp [MemoryAgrees]
  have emptySizes : FrameSizes [] (fun _ => none) Mem.empty := by simp [FrameSizes]
  obtain ⟨packed, sizes, agrees⟩ := allocation_agrees (.nil (base := 0)) emptySizes Mem.empty_wellFormed
    initialAgree fn.stackSize clearInterval
  let sourceFrame : Cminor.Activation :=
    ⟨env, (Mem.empty.alloc fn.stackSize).1, fn.stackSize, fn.body, []⟩
  let start := Cminor.State.run sourceFrame [] (Mem.empty.alloc fn.stackSize).2
  let index := rank fn.body []
  refine ⟨target, f, .run before [] (runtimeStore 0 bytes), index, lowered, exported, result, invoke, ?_⟩
  refine ⟨table, .run after [] (runtimeStore fn.stackSize afterBytes),
    ⟨small, representable, functions, resolve⟩, .refl start, reached, ?_⟩
  have frame : FrameMatch p table currentBases sourceFrame after 0 fn [] [.plain .unreachable] := by
    refine ⟨List.mem_of_getElem? found, rfl, localMatch, ?_, by simp [sourceFrame], rfl, result⟩
    have resultType : f.result = some .i64 := result
    simpa [sourceFrame, after, before, resultType] using
      (Continuation.entry (ctx := functionContext fn table) (cap := Contracts.wasmLabelDepth fn.body))
  have live : LiveMemory currentBases [(sourceFrame.stackBlock, fn.stackSize)] (0 + fn.stackSize)
      budget (Mem.empty.alloc fn.stackSize).2 afterBytes :=
    ⟨Mem.alloc_wellFormed Mem.empty_wellFormed fn.stackSize, packed, sizes, agrees,
      by simpa [newSize, budgetNat] using capacity, by simpa [newSize] using wasmSize,
      by simpa [newSize] using aligned⟩
  have canonical := Canonical.run (src := sourceFrame) (tgt := after) (budget := budget) .nil rfl frame rfl live
  simpa only [sourceFrame, Nat.zero_add] using canonical

end CminorToWasm

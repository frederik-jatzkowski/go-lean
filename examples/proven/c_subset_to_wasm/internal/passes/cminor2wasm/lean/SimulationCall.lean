import internal.passes.cminor2wasm.lean.SimulationRel

namespace CminorToWasm

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

private theorem mapM_length {A B : Type} {f : A → Option B} {xs : List A} {ys : List B}
    (evaluated : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases evaluated; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at evaluated
    obtain ⟨y, _, tail⟩ := Option.bind_eq_some_iff.mp evaluated
    obtain ⟨rest, restEval, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    simp [ih restEval]

private theorem args_mono {bases new values reprs}
    (args : RepresentsArgs bases values reprs) (keep : ∀ b a, bases b = some a → new b = some a) :
    RepresentsArgs new values reprs := by
  induction args with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.mono keep) ih

private theorem enter_shape {fn values mem entered newMem}
    (h : Cminor.enter fn values mem = some (entered, newMem)) :
    ∃ env, Imp.bindLocals fn.params fn.locals values = some env ∧
      entered = ⟨env, (mem.alloc fn.stackSize).1, fn.stackSize, fn.body, []⟩ ∧
      newMem = (mem.alloc fn.stackSize).2 := by
  obtain ⟨env, bound, result⟩ := Option.bind_eq_some_iff.mp h
  have eq := (Option.some.inj result).symm
  exact ⟨env, bound, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

private theorem replaceBase (reprs : List Wasm.Value) (count : Nat) (base : Nat) :
    (reprs ++ List.replicate count (Wasm.Value.i64 0) ++ [Wasm.Value.i32 0]).set (reprs.length + count)
      (.i32 (BitVec.ofNat 32 base)) =
    reprs ++ List.replicate count (.i64 0) ++ [.i32 (BitVec.ofNat 32 base)] := by
  have size : (reprs ++ List.replicate count (Wasm.Value.i64 0)).length = reprs.length + count := by simp
  rw [← size, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

theorem call_progress {p q table budget src tgt cs ts mem bytes frames base prior fn kinds tail}
    (m : ModuleMatch p q table budget)
    (callers : CallersMatch p table cs ts frames base prior)
    (fresh : prior src.stackBlock = none)
    (frame : FrameMatch p table (extendBases prior src.stackBlock base) src tgt base fn kinds tail)
    (code : tgt.code = stmtCode (functionContext fn table) kinds src.code ++ tail)
    (memory : LiveMemory (extendBases prior src.stackBlock base)
      (frames ++ [(src.stackBlock, src.stackBytes)]) (base + src.stackBytes) budget mem bytes)
    {dst id : Id} {args : List Cminor.Expr} {callee : Cminor.Function} {values : List Value}
    {entered : Cminor.Activation} {newMem : Mem}
    (isCall : src.code = .call dst id args) (lookup : p.functions[id]? = some callee)
    (evaluated : args.mapM (Cminor.eval mem src) = some values)
    (enter : Cminor.enter callee values mem = some (entered, newMem))
    (bounded : Cminor.stackUsage (.run entered (⟨dst, {src with code := .skip}⟩ :: cs) newMem) ≤ budget) :
    WasmProgress p q table budget (rank src.code src.kont)
      (.run entered (⟨dst, {src with code := .skip}⟩ :: cs) newMem)
      (.run tgt ts (runtimeStore (base + src.stackBytes) bytes)) := by
  obtain ⟨env, bound, enteredShape, memShape⟩ := enter_shape enter
  subst entered newMem
  let top := base + src.stackBytes
  have fits : top + callee.stackSize ≤ budget := by
    dsimp [top]
    rw [callers.usage]
    simpa [top, Cminor.stackUsage, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using bounded
  have baseSmall : base < 2 ^ 32 := by dsimp [top] at fits; have := m.budget_small; omega
  have topSmall : top < 2 ^ 32 := by have := m.budget_small; omega
  have sizeSmall : callee.stackSize < 2 ^ 32 := by have := m.budget_small; omega
  have budgetWide : budget < 2 ^ 64 := by have := m.budget_small; omega
  have sizeWide : callee.stackSize < 2 ^ 64 := by omega
  have budgetNat : (UInt64.ofNat budget).toNat = budget := by simp [Nat.mod_eq_of_lt budgetWide]
  have sizeNat : (UInt64.ofNat callee.stackSize).toNat = callee.stackSize := by simp [Nat.mod_eq_of_lt sizeWide]
  let ctx := functionContext fn table
  let st := runtimeStore top bytes
  have agreement := frame.expressions m baseSmall memory.agrees memory.wasmSize top
  obtain ⟨arity, _, _⟩ := bindLocals_shape bound
  have evalLen := mapM_length evaluated
  change Nat at id
  let fnIndex := UInt64.ofNat (id + 1)
  have idIn := (List.getElem?_eq_some_iff.mp lookup).choose
  have tableFits := m.representable.1
  have indexNat : fnIndex.toNat = id + 1 := by
    simp [fnIndex, Nat.mod_eq_of_lt (show id + 1 < 2 ^ 64 by omega)]
  have resolved : ctx.«field:Functions»[ClightToCminor.encodeId id]? =
      some ⟨fnIndex, UInt64.ofNat args.length⟩ := by
    change table.get? (ClightToCminor.encodeId id) = _
    rw [m.resolve id, lookup]
    simp [fnIndex, arity, evalLen]
  let actual := decodeFunction («emitFunction» (IR.encodeFunction callee) table (UInt64.ofNat budget))
  have targetFound : q.functions[fnIndex.toNat]? = some actual := by
    rw [indexNat]
    simp [m.functions, lookup, actual]
  obtain ⟨params, locals, result⟩ := emitted_signature callee table (UInt64.ofNat budget)
  have targetParams : actual.params = List.replicate values.length .i64 := by
    simpa [actual, arity] using params
  obtain ⟨reprs, before, represented, enteredTarget, ranCall⟩ := call_runs (p := q) (ctx := ctx)
    (f := tgt) (cs := ts) kinds agreement dst id args evaluated fnIndex resolved actual targetFound targetParams tail
  let suspended := { tgt with stack := [], code := variableSet (withLabels ctx kinds) dst ++ tail }
  have startEq : Wasm.State.run tgt ts st =
      exprState tgt ts st (stmtCode ctx kinds (.call dst id args) ++ tail) [] := by
    simp only [exprState, ctx, ← isCall, ← code]
    cases tgt
    have same := frame.stack
    dsimp at same
    rw [same]
  have called : Runs (Wasm.Step q) (.run tgt ts st) [] (.run before (suspended :: ts) st) := by
    rwa [startEq]
  -- The callee starts above every live caller, with a fresh source block.
  let oldBases := extendBases prior src.stackBlock base
  let newBlock := (mem.alloc callee.stackSize).1
  let newBases := extendBases oldBases newBlock top
  have freshBlock : oldBases newBlock = none := alloc_block_unmapped memory.sizes memory.wf callee.stackSize
  have keep : ∀ b a, oldBases b = some a → newBases b = some a := by
    intro b a mapped
    have neq : b ≠ newBlock := by intro same; subst b; rw [freshBlock] at mapped; contradiction
    simp [newBases, extendBases, neq, mapped]
  have newArgs := args_mono represented keep
  have types : reprs.map Wasm.Value.ty = actual.params := represented.types.trans targetParams.symm
  have beforeShape : before =
      ⟨reprs ++ actual.locals.map (·.int 0), [], actual.body,
        [⟨actual.result, [], [], none⟩], actual.result⟩ := by
    simpa [Wasm.enter, types] using enteredTarget.symm
  have localsBefore : before.locals = reprs ++ List.replicate callee.locals.length (.i64 0) ++ [.i32 0] := by
    simp [beforeShape, actual, locals, List.append_assoc, List.map_replicate, Wasm.Ty.int]
  have initialLocals : LocalsMatch newBases callee env before.locals 0 := by
    rw [localsBefore]
    exact bindLocals_match bound newArgs 0
  let slot := (functionContext callee table).«field:StackBase»
  have counts := (m.representable.2 callee (List.mem_of_getElem? lookup)).1
  have saved := locals_saved_base initialLocals counts table
  let afterTail := stmtCode (functionContext callee table) [] callee.body ++ [.plain .unreachable]
  have body : before.code = decodeCode («growFrame» slot (UInt64.ofNat callee.stackSize) (UInt64.ofNat budget)) ++ afterTail := by
    have fitsWord : UInt64.ofNat (min callee.stackSize (2 ^ 32)) ≤ UInt64.ofNat budget := by
      rw [UInt64.le_iff_toNat_le, Nat.min_eq_left (Nat.le_of_lt sizeSmall), sizeNat, budgetNat]
      omega
    simpa [beforeShape, actual, afterTail, stmtCode, withLabels, functionContext, slot, List.append_assoc,
      Nat.min_eq_left (Nat.le_of_lt sizeSmall)] using emitted_body table (UInt64.ofNat budget) fitsWord
  have helper : q.functions[0]? = some (decodeFunction «clearFrame») := by simp [m.functions]
  let sp := BitVec.ofNat 32 top
  have spNat : sp.toNat = top := by simp [sp, Nat.mod_eq_of_lt topSmall]
  obtain ⟨cleared, size, clearedBytes, ranPrologue⟩ := growFrame_runs q before (suspended :: ts)
    afterTail bytes sp 0 slot (UInt64.ofNat callee.stackSize) (UInt64.ofNat budget) saved
    (by simpa [spNat, sizeNat, budgetNat] using fits) (by simpa [budgetNat] using m.budget_small)
    (by simpa [budgetNat] using memory.capacity) memory.aligned helper
  let after := {before with locals := before.locals.set slot.toNat (.i32 sp), code := afterTail}
  have reached : Runs (Wasm.Step q) (.run before (suspended :: ts) st) []
      (.run after (suspended :: ts) (runtimeStore (top + callee.stackSize) cleared)) := by
    have beforeCode : { before with code := before.code } = before := by cases before; rfl
    rw [← body, beforeCode, spNat, sizeNat] at ranPrologue
    exact ranPrologue
  have clears : ∀ i, cleared[i]? = if top ≤ i ∧ i < top + callee.stackSize then some 0 else bytes[i]? := by
    have fitsTop : top + callee.stackSize < 2 ^ 32 := Nat.lt_of_le_of_lt fits m.budget_small
    simpa [spNat, sizeNat, Nat.mod_eq_of_lt fitsTop] using clearedBytes
  obtain ⟨packed, sizes, agrees⟩ := allocation_agrees memory.layout memory.sizes memory.wf memory.agrees
    callee.stackSize clears
  refine Or.inl ⟨rank callee.body [], .run after (suspended :: ts) (runtimeStore (top + callee.stackSize) cleared), ?_, ?_⟩
  · apply positive_of_ne (called.append reached)
    intro same
    have eq := congrArg (fun s => match s with | .run _ stack _ => stack.length | _ => 0) same
    simp at eq
  · let caller : Cminor.Caller := ⟨dst, {src with code := .skip}⟩
    have older : CallersMatch p table (caller :: cs) (suspended :: ts)
        (frames ++ [(src.stackBlock, src.stackBytes)]) top oldBases := by
      refine .cons callers fresh ?_ rfl rfl
      exact ⟨frame.member, frame.stackSize, frame.localValues, frame.control,
        Nat.le_trans (Nat.le_add_right _ _) frame.room, rfl, frame.result⟩
    have locs : LocalsMatch newBases callee env after.locals sp := by
      have slotNat : slot.toNat = reprs.length + callee.locals.length := by
        change (functionContext callee table).«field:StackBase».toNat = _
        rw [function_base_local]
        have within : callee.params.length + callee.locals.length < 2 ^ 64 := by omega
        calc
          _ = callee.params.length + callee.locals.length := by simp [Nat.mod_eq_of_lt within]
          _ = _ := by rw [arity, represented.length]
      change LocalsMatch newBases callee env (before.locals.set slot.toNat (.i32 sp)) sp
      rw [localsBefore, slotNat, replaceBase]
      exact bindLocals_match bound newArgs sp
    have res : actual.result = some .i64 := result
    let active : Cminor.Activation := ⟨env, newBlock, callee.stackSize, callee.body, []⟩
    refine .run (src := active) (tgt := after) (bytes := cleared)
      (fn := callee) (kinds := []) (tail := [.plain .unreachable]) older freshBlock
      ⟨List.mem_of_getElem? lookup, rfl, locs, ?_, by simp [active], ?_, ?_⟩ rfl
      ⟨Mem.alloc_wellFormed memory.wf callee.stackSize, packed, sizes, agrees,
        by simpa [size] using memory.capacity, by simpa [size] using memory.wasmSize,
        by simpa [size] using memory.aligned⟩
    · simpa [after, beforeShape, res] using
        (Continuation.entry (ctx := functionContext callee table) (cap := Contracts.wasmLabelDepth callee.body))
    · simp [after, beforeShape]
    · simpa [after, beforeShape] using res

end CminorToWasm

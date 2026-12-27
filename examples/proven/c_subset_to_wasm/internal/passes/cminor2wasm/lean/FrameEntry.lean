import internal.passes.cminor2wasm.lean.FrameLoop

namespace CminorToWasm

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

private def endCode (size : Nat) : List Wasm.Plain :=
  [.globalGet 0, .convert .extendI32U, .const (.i64 (BitVec.ofNat 64 size)), .bin .i64 .add]

private def prefixCode (slot size budget : Nat) : List Wasm.Plain :=
  [.globalGet 0, .localSet slot] ++ endCode size ++
    [.const (.i64 (BitVec.ofNat 64 budget)), .bin .i64 .leU]

private def commitCode (slot size : Nat) : List Wasm.Plain :=
  endCode size ++ [.convert .wrapI64, .globalSet 0, .localGet slot, .globalGet 0]

private def guardCode : Wasm.Instr := .ite none [] [.plain .unreachable]

private def growCode (slot size budget : Nat) : List Wasm.Instr :=
  (prefixCode slot size budget).map Wasm.Instr.plain ++ guardCode ::
    (commitCode slot size).map Wasm.Instr.plain ++ [.call 0]

private theorem grow_decode (slot size budget : UInt64) :
    decodeCode («growFrame» slot size budget) = growCode slot.toNat size.toNat budget.toNat := by
  rfl

private def shadowStore (sp : BitVec 32) (bytes : ByteArray) : Wasm.Store :=
  ⟨[⟨.i32 sp, true⟩], some bytes⟩

private theorem slot_updated (locals : List Wasm.Value) (slot : Nat) (old sp : BitVec 32)
    (saved : locals[slot]? = some (.i32 old)) :
    Wasm.changeLocal locals slot (.i32 sp) = some (locals.set slot (.i32 sp)) := by
  simp [Wasm.changeLocal, saved, Wasm.Value.ty]

private theorem end_word (sp : BitVec 32) (size budget : Nat)
    (fits : sp.toNat + size ≤ budget) (bounded : budget < 2 ^ 32) :
    let word := BitVec.ofNat 64 sp.toNat + BitVec.ofNat 64 size
    word.ule (BitVec.ofNat 64 budget) = true ∧
    BitVec.ofNat 32 word.toNat = BitVec.ofNat 32 (sp.toNat + size) := by
  have spSmall : sp.toNat < 2 ^ 64 := Nat.lt_trans sp.isLt (by decide)
  have sizeSmall : size < 2 ^ 64 := by omega
  have budgetSmall : budget < 2 ^ 64 := by omega
  have endSmall : sp.toNat + size < 2 ^ 64 := by omega
  simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt spSmall,
    Nat.mod_eq_of_lt sizeSmall, Nat.mod_eq_of_lt budgetSmall, Nat.mod_eq_of_lt endSmall]
  exact ⟨decide_eq_true fits, True.intro⟩

private theorem prefix_runs (p : Wasm.Program) (f : Wasm.Frame) (cs : List Wasm.Frame)
    (tail : List Wasm.Instr) (mem : ByteArray) (sp old : BitVec 32) (slot size budget : Nat)
    (saved : f.locals[slot]? = some (.i32 old)) (fits : sp.toNat + size ≤ budget)
    (bounded : budget < 2 ^ 32) :
    Imp.Runs (Wasm.Step p)
      (.run { f with code := (prefixCode slot size budget).map Wasm.Instr.plain ++ tail }
        cs (shadowStore sp mem)) []
      (.run { f with
        locals := f.locals.set slot (.i32 sp)
        stack := .i32 1 :: f.stack
        code := tail } cs (shadowStore sp mem)) := by
  refine execPlain_runs p (prefixCode slot size budget) tail cs f.labels f.result
    (before := (f.stack, f.locals, shadowStore sp mem))
    (after := (.i32 1 :: f.stack, f.locals.set slot (.i32 sp), shadowStore sp mem)) ?_
  have stored := slot_updated f.locals slot old sp saved
  have le := (end_word sp size budget fits bounded).1
  simp [execPlain, prefixCode, endCode, Wasm.prim, shadowStore, stored, Wasm.binResult,
    Imp.apply, Except.map, le, -BitVec.ofNat_toNat]

private theorem commit_runs (p : Wasm.Program) (f : Wasm.Frame) (cs : List Wasm.Frame)
    (tail : List Wasm.Instr) (mem : ByteArray) (sp : BitVec 32) (slot size budget : Nat)
    (saved : f.locals[slot]? = some (.i32 sp)) (fits : sp.toNat + size ≤ budget)
    (bounded : budget < 2 ^ 32) :
    let top := BitVec.ofNat 32 (sp.toNat + size)
    Imp.Runs (Wasm.Step p)
      (.run { f with code := (commitCode slot size).map Wasm.Instr.plain ++ tail }
        cs (shadowStore sp mem)) []
      (.run { f with code := tail, stack := .i32 top :: .i32 sp :: f.stack } cs (shadowStore top mem)) := by
  refine execPlain_runs p (commitCode slot size) tail cs f.labels f.result
    (before := (f.stack, f.locals, shadowStore sp mem))
    (after := (.i32 (BitVec.ofNat 32 (sp.toNat + size)) :: .i32 sp :: f.stack, f.locals,
      shadowStore (BitVec.ofNat 32 (sp.toNat + size)) mem)) ?_
  have small : sp.toNat + size < 18446744073709551616 := by omega
  simp [execPlain, commitCode, endCode, Wasm.prim, shadowStore, Wasm.binResult,
    Imp.apply, Except.map, Wasm.changeGlobal, Wasm.Value.ty, saved, Nat.mod_eq_of_lt small, -BitVec.ofNat_toNat]

/-- The prologue reserves and clears one bounded frame, preserving its incoming
stack pointer in the saved-base local. -/
theorem growFrame_runs (p : Wasm.Program) (f : Wasm.Frame) (cs : List Wasm.Frame)
    (tail : List Wasm.Instr) (mem : ByteArray) (sp old : BitVec 32) (slot size budget : UInt64)
    (saved : f.locals[slot.toNat]? = some (.i32 old))
    (fits : sp.toNat + size.toNat ≤ budget.toNat) (bounded : budget.toNat < 2 ^ 32)
    (capacity : budget.toNat ≤ mem.size) (aligned : mem.size % 4 = 0)
    (helper : p.functions[0]? = some (decodeFunction «clearFrame»)) :
    let top := BitVec.ofNat 32 (sp.toNat + size.toNat)
    ∃ next, next.size = mem.size ∧
      (∀ i, next[i]? = if sp.toNat ≤ i ∧ i < top.toNat then some 0 else mem[i]?) ∧
      Imp.Runs (Wasm.Step p)
        (.run { f with code := decodeCode («growFrame» slot size budget) ++ tail } cs (shadowStore sp mem))
        [] (.run { f with locals := f.locals.set slot.toNat (.i32 sp), code := tail } cs (shadowStore top next)) := by
  let top := BitVec.ofNat 32 (sp.toNat + size.toNat)
  have topNat : top.toNat = sp.toNat + size.toNat :=
    BitVec.toNat_ofNat _ _ |>.trans (Nat.mod_eq_of_lt (by omega))
  let updated := { f with locals := f.locals.set slot.toNat (.i32 sp) }
  let rest := (commitCode slot.toNat size.toNat).map Wasm.Instr.plain ++ .call 0 :: tail
  have prefixRun := prefix_runs p f cs (guardCode :: rest) mem sp old slot.toNat size.toNat budget.toNat
    saved fits bounded
  have guardRun :
      Imp.Runs (Wasm.Step p)
        (.run { updated with code := guardCode :: rest, stack := .i32 1 :: f.stack } cs (shadowStore sp mem))
        [] (.run { updated with code := rest } cs (shadowStore sp mem)) := by
    refine .next (Wasm.Step.ifTrue (f := updated) (c := 1#32) (by decide)) ?_
    exact .next (Wasm.Step.endLabel (f := {updated with stack := []})
      (l := ⟨none, rest, f.stack, none⟩) (values := []) rfl) (.refl _)
  have updatedSaved : updated.locals[slot.toNat]? = some (.i32 sp) := by
    have inRange : slot.toNat < f.locals.length := (List.getElem?_eq_some_iff.mp saved).choose
    simp [updated, inRange]
  have committed := commit_runs p updated cs (.call 0 :: tail) mem sp slot.toNat size.toNat budget.toNat
    updatedSaved fits bounded
  let clear : Wasm.Frame :=
    ⟨clearLocals sp top 0 0 0, [], (decodeFunction «clearFrame»).body, [⟨none, [], [], none⟩], none⟩
  have clearEntry : Wasm.enter (decodeFunction «clearFrame») [.i32 sp, .i32 top] = some clear := rfl
  have invoke : Wasm.invoke p 0 (.i32 top :: .i32 sp :: f.stack) = some (clear, f.stack) := by
    simp [Wasm.invoke, helper]
    change (Wasm.enter (decodeFunction «clearFrame») [.i32 sp, .i32 top]).bind
      (fun frame => some (frame, f.stack)) = some (clear, f.stack)
    rw [clearEntry]
    rfl
  obtain ⟨next, sizeEq, changed, cleared⟩ := clearFrame_runs p
    ({ updated with code := tail } :: cs) [⟨.i32 top, true⟩] mem sp top
    (by rw [topNat]; omega) (by rw [topNat]; omega) aligned clearEntry
  refine ⟨next, sizeEq, changed, ?_⟩
  rw [grow_decode]
  change Imp.Runs (Wasm.Step p)
    (.run { f with code := growCode slot.toNat size.toNat budget.toNat ++ tail } cs (shadowStore sp mem))
    [] (.run { updated with code := tail } cs (shadowStore top next))
  simp only [growCode, List.append_assoc, List.cons_append, List.nil_append]
  exact append_runs prefixRun (append_runs guardRun (append_runs committed
    (.next (Wasm.Step.call (f := {updated with stack := .i32 top :: .i32 sp :: f.stack}) invoke) cleared)))

end CminorToWasm

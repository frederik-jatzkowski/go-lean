import internal.passes.cminor2wasm.lean.FrameClear

namespace CminorToWasm

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

private def testCode : List Wasm.Plain := [.localGet 0, .localGet 1, .bin .i32 .eq]

private def advanceCode : List Wasm.Plain :=
  [.localGet 0, .const (.i32 1), .bin .i32 .add, .localSet 0]

private def iterationTail : List Wasm.Instr :=
  advanceCode.map Wasm.Instr.plain ++ [.br 0]

private def loopCode : List Wasm.Instr :=
  testCode.map Wasm.Instr.plain ++ .brIf 1 :: decodeCode «clearByte» ++ iterationTail

private def loopLabels : List Wasm.Label :=
  [⟨none, [], [], some loopCode⟩, ⟨none, [], [], none⟩, ⟨none, [], [], none⟩]

private def loopFrame (cursor limit lane addr word : BitVec 32) : Wasm.Frame :=
  ⟨clearLocals cursor limit lane addr word, [], loopCode, loopLabels, none⟩

private def frameStore (globals : List Wasm.Global) (bytes : ByteArray) : Wasm.Store :=
  ⟨globals, some bytes⟩

private theorem loopTest (p : Wasm.Program) (cs : List Wasm.Frame) (st : Wasm.Store)
    (cursor limit lane addr word : BitVec 32) :
    let frame := loopFrame cursor limit lane addr word
    Imp.Runs (Wasm.Step p) (.run frame cs st) []
      (.run { frame with
        code := .brIf 1 :: decodeCode «clearByte» ++ iterationTail
        stack := [.i32 (if cursor = limit then 1#32 else 0#32)] } cs st) := by
  refine execPlain_runs p testCode _ cs loopLabels none
    (before := ([], clearLocals cursor limit lane addr word, st))
    (after := ([.i32 (if cursor = limit then 1#32 else 0#32)], clearLocals cursor limit lane addr word, st)) ?_
  simp [execPlain, testCode, clearLocals, Wasm.prim, Wasm.binResult, Imp.apply, Except.map]

private theorem loopAdvance (p : Wasm.Program) (cs : List Wasm.Frame) (st : Wasm.Store)
    (cursor limit lane addr word : BitVec 32) :
    Imp.Runs (Wasm.Step p) (.run { loopFrame cursor limit lane addr word with code := iterationTail } cs st) []
      (.run (loopFrame (cursor + 1) limit lane addr word) cs st) := by
  have prefixRun := execPlain_runs p advanceCode [.br 0] cs loopLabels none
    (before := ([], clearLocals cursor limit lane addr word, st))
    (after := ([], clearLocals (cursor + 1) limit lane addr word, st)) (by
      simp [execPlain, advanceCode, clearLocals, Wasm.prim, Wasm.binResult, Imp.apply, Except.map,
        Wasm.Value.ty, Wasm.changeLocal, List.set])
  refine append_runs prefixRun ?_
  exact .next (Wasm.Step.br (f := loopFrame (cursor + 1) limit lane addr word) rfl) (.refl _)

private def ClearedRange (before after : ByteArray) (start stop : Nat) : Prop :=
  after.size = before.size ∧
  ∀ i, after[i]? = if start ≤ i ∧ i < stop then some 0 else before[i]?

private theorem clearLoop (p : Wasm.Program) (cs : List Wasm.Frame) (globals : List Wasm.Global)
    (mem : ByteArray) (cursor limit lane addr word : BitVec 32)
    (valid : cursor.toNat ≤ limit.toNat) (fits : limit.toNat ≤ mem.size)
    (aligned : mem.size % 4 = 0) :
    ∃ next, ClearedRange mem next cursor.toNat limit.toNat ∧
      Imp.Runs (Wasm.Step p)
        (.run (loopFrame cursor limit lane addr word) cs (frameStore globals mem)) []
        (Wasm.finish [] cs (frameStore globals next)) := by
  have tested := loopTest p cs (frameStore globals mem) cursor limit lane addr word
  by_cases done : cursor = limit
  · subst cursor
    refine ⟨mem, ⟨rfl, fun i => (ite_eq_right (by omega)).symm⟩, append_runs tested ?_⟩
    rw [show (if limit = limit then 1#32 else 0#32) = 1#32 from ite_eq_left rfl]
    have stop := Wasm.Step.brIfTrue (p := p) (f := loopFrame limit limit lane addr word)
      (st := frameStore globals mem) (cs := cs) (depth := 1) (c := 1#32)
      (rest := []) (tail := decodeCode «clearByte» ++ iterationTail) (by decide)
      (target := { loopFrame limit limit lane addr word with code := [], labels := [⟨none, [], [], none⟩] }) rfl
    refine .next stop (.next (Wasm.Step.endLabel (f := loopFrame limit limit lane addr word)
      (l := ⟨none, [], [], none⟩) (values := []) rfl) ?_)
    exact .next (Wasm.Step.endFunction (f := loopFrame limit limit lane addr word) rfl) (.refl _)
  · have cursorBefore : cursor.toNat < limit.toNat := by
      exact Nat.lt_of_le_of_ne valid (fun eq => done (BitVec.eq_of_toNat_eq eq))
    have advanced : (cursor + 1).toNat = cursor.toNat + 1 := by
      simp only [BitVec.toNat_add]
      change (cursor.toNat + 1) % (2 ^ 32) = _
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt cursorBefore) limit.isLt)
    obtain ⟨mid, lane', addr', word', size, bytes, clearing⟩ :=
      clearByte_runs p (loopFrame cursor limit lane addr word) iterationTail cs mem globals
        cursor limit lane addr word (Nat.lt_of_lt_of_le cursorBefore fits) aligned
    obtain ⟨next, ⟨nextSize, nextBytes⟩, rest⟩ := clearLoop p cs globals mid (cursor + 1) limit lane' addr' word'
      (advanced ▸ Nat.succ_le_of_lt cursorBefore) (size.symm ▸ fits) (size.symm ▸ aligned)
    refine ⟨next, ⟨nextSize.trans size, ?_⟩, append_runs tested ?_⟩
    · intro i
      rw [nextBytes, bytes, advanced]
      by_cases after : cursor.toNat + 1 ≤ i ∧ i < limit.toNat
      · rw [ite_eq_left after, ite_eq_left (by omega)]
      · rw [ite_eq_right after]
        by_cases same : i = cursor.toNat
        · rw [ite_eq_left same, ite_eq_left (by omega)]
        · rw [ite_eq_right same, ite_eq_right (by omega)]
    · simp only [ite_eq_right done]
      exact .next (Wasm.Step.brIfFalse (f := loopFrame cursor limit lane addr word) (rest := []))
        (append_runs clearing (append_runs (loopAdvance p cs (frameStore globals mid) cursor limit lane' addr' word') rest))
termination_by limit.toNat - cursor.toNat
decreasing_by omega

/-- The generated helper, when entered with a valid interval, returns without a
value and zeroes precisely that half-open interval of linear memory. -/
theorem clearFrame_runs (p : Wasm.Program) (cs : List Wasm.Frame) (globals : List Wasm.Global)
    (mem : ByteArray) (start stop : BitVec 32)
    (valid : start.toNat ≤ stop.toNat) (fits : stop.toNat ≤ mem.size) (aligned : mem.size % 4 = 0)
    {frame : Wasm.Frame}
    (enter : Wasm.enter (decodeFunction «clearFrame») [.i32 start, .i32 stop] = some frame) :
    ∃ next, next.size = mem.size ∧
      (∀ i, next[i]? = if start.toNat ≤ i ∧ i < stop.toNat then some 0 else mem[i]?) ∧
      Imp.Runs (Wasm.Step p) (.run frame cs ⟨globals, some mem⟩) [] (Wasm.finish [] cs ⟨globals, some next⟩) := by
  let top : Wasm.Frame :=
    ⟨clearLocals start stop 0 0 0, [], [.block none [.loop none loopCode]], [⟨none, [], [], none⟩], none⟩
  have entry : Wasm.enter (decodeFunction «clearFrame») [.i32 start, .i32 stop] = some top := rfl
  have same : frame = top := Option.some.inj (enter.symm.trans entry)
  subst frame
  obtain ⟨next, ⟨size, bytes⟩, runs⟩ := clearLoop p cs globals mem start stop 0 0 0 valid fits aligned
  refine ⟨next, size, bytes, ?_⟩
  exact .next (Wasm.Step.block (f := top)) (.next
    (Wasm.Step.loop (f := Wasm.inLabel top none [.loop none loopCode] [] none)) runs)

end CminorToWasm

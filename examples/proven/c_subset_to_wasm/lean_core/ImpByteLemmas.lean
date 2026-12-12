import internal.passes.clight2cminor.lean.Spec
import lean_core.MemoryLemmas

namespace Imp

open Core

theorem loadBytes_congr {left right : Nat → Option UInt8} {a b count : Nat}
    (same : ∀ i, i < count → left (a + i) = right (b + i)) :
    loadBytes left a count = loadBytes right b count := by
  induction count generalizing a b with
  | zero => rfl
  | succ n ih =>
    have head : left a = right b := by simpa using same 0 (Nat.zero_lt_succ n)
    have tail : loadBytes left (a + 1) n = loadBytes right (b + 1) n := by
      apply ih
      intro i hi
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using same (i + 1) (Nat.succ_lt_succ hi)
    simp only [loadBytes, head, tail]

theorem loadBytes_exists {read : Nat → Option UInt8} {start count : Nat}
    (readable : ∀ i, i < count → ∃ byte, read (start + i) = some byte) :
    ∃ word, loadBytes read start count = some word := by
  induction count generalizing start with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨head, first⟩ := readable 0 (Nat.zero_lt_succ n)
    obtain ⟨tail, rest⟩ := ih (start := start + 1) (fun i hi => by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using readable (i + 1) (Nat.succ_lt_succ hi))
    simp only [Nat.add_zero] at first
    exact ⟨head.toNat + 256 * tail, by simp [loadBytes, first, rest]⟩

theorem loadBytes_spec {read : Nat → Option UInt8} {start count word : Nat}
    (loaded : loadBytes read start count = some word) :
    word < 256 ^ count ∧
    ∀ i, i < count → read (start + i) = some (UInt8.ofNat (word / 256 ^ i)) := by
  induction count generalizing start word with
  | zero =>
    have eq : word = 0 := by simpa [loadBytes] using loaded.symm
    subst word
    exact ⟨by decide, fun _ h => by omega⟩
  | succ n ih =>
    cases first : read start with
    | none => simp [loadBytes, first] at loaded
    | some low =>
      cases rest : loadBytes read (start + 1) n with
      | none => simp [loadBytes, first, rest] at loaded
      | some high =>
        have eq : low.toNat + 256 * high = word := by simpa [loadBytes, first, rest] using loaded
        subst word
        obtain ⟨range, bytes⟩ := ih rest
        have lowRange : low.toNat < 256 := low.toNat_lt
        refine ⟨?_, ?_⟩
        · rw [Nat.pow_succ]
          omega
        · intro i inside
          cases i with
          | zero =>
            rw [Nat.add_zero, Nat.pow_zero, Nat.div_one, first]
            apply congrArg some
            apply UInt8.toNat_inj.mp
            change low.toNat = (low.toNat + 256 * high) % 256
            omega
          | succ i =>
            have divide : (low.toNat + 256 * high) / 256 = high := by
              rw [Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt lowRange, Nat.zero_add]
            rw [Nat.pow_succ, Nat.mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul, divide]
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using bytes i (Nat.lt_of_succ_lt_succ inside)

/-- Lift a simulation for one byte store to a simulation for the full
little-endian store. The two memories may use different base addresses. -/
theorem storeBytes_simulates {M N : Type} {rel : M → N → Prop}
    {left : M → Nat → UInt8 → Option M} {right : N → Nat → UInt8 → Option N}
    {m m' : M} {t : N} {a b word count : Nat}
    (step : ∀ i, i < count → ∀ {x x' y byte}, rel x y → left x (a + i) byte = some x' →
      ∃ y', right y (b + i) byte = some y' ∧ rel x' y')
    (related : rel m t) (written : storeBytes left m a word count = some m') :
    ∃ t', storeBytes right t b word count = some t' ∧ rel m' t' := by
  induction count generalizing m t a b word with
  | zero =>
    have eq : m = m' := by simpa only [storeBytes, Option.some.injEq] using written
    subst m'
    exact ⟨t, rfl, related⟩
  | succ n ih =>
    cases stored : left m a (UInt8.ofNat word) with
    | none => simp [storeBytes, stored] at written
    | some next =>
      have atHead : left m (a + 0) (UInt8.ofNat word) = some next := by
        simpa using stored
      obtain ⟨next', head, afterHead⟩ := step 0 (Nat.zero_lt_succ n) related atHead
      have leftTail : storeBytes left next (a + 1) (word / 256) n = some m' := by
        simpa [storeBytes, stored] using written
      obtain ⟨final, tail, afterTail⟩ := ih (a := a + 1) (b := b + 1) (word := word / 256)
        (fun i hi {_ _ _ _} hxy hstore => by
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using
            step (i + 1) (Nat.succ_lt_succ hi) hxy
              (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hstore)) afterHead leftTail
      have atTargetHead : right t b (UInt8.ofNat word) = some next' := by simpa using head
      exact ⟨final, by simpa [storeBytes, atTargetHead] using tail, afterTail⟩

theorem storeBytes_shape {mem next : Mem} {block : BlockID} {start word count : Nat}
    (written : storeBytes (·.store block) mem start word count = some next) :
    (∀ other, next.blockSize other = mem.blockSize other) ∧
    (mem.WellFormed → next.WellFormed) := by
  induction count generalizing mem start word with
  | zero =>
    have eq : mem = next := by simpa only [storeBytes, Option.some.injEq] using written
    subst next
    exact ⟨fun _ => rfl, id⟩
  | succ n ih =>
    cases head : mem.store block start (UInt8.ofNat word) with
    | none => simp [storeBytes, head] at written
    | some mid =>
      have tail : storeBytes (·.store block) mid (start + 1) (word / 256) n = some next := by
        simpa [storeBytes, head] using written
      obtain ⟨sizes, wf⟩ := ih tail
      exact ⟨fun other => (sizes other).trans (Mem.store_blockSize head other),
        fun valid => wf (Mem.store_wellFormed valid head)⟩

theorem storeBytes_bounds {mem next : Mem} {block : BlockID} {start word count size : Nat}
    (allocated : mem.blockSize block = some size) (positive : 0 < count)
    (written : storeBytes (·.store block) mem start word count = some next) :
    start + count ≤ size := by
  induction count generalizing mem start word with
  | zero => omega
  | succ n ih =>
    cases head : mem.store block start (UInt8.ofNat word) with
    | none => simp [storeBytes, head] at written
    | some mid =>
      have inBounds : start < size := by
        obtain ⟨actual, eq, less⟩ := (Mem.exists_store_iff mem block start _).mp ⟨mid, head⟩
        have : actual = size := by simpa [allocated] using eq.symm
        simpa [this] using less
      cases n with
      | zero => omega
      | succ n =>
        have tail : storeBytes (·.store block) mid (start + 1) (word / 256) (n + 1) = some next := by
          simpa [storeBytes, head] using written
        have sameSize := (Mem.store_blockSize head block).trans allocated
        have := ih sameSize (Nat.zero_lt_succ n) tail
        omega

theorem storeBytes_exists {mem : Mem} {block : BlockID} {start word count size : Nat}
    (allocated : mem.blockSize block = some size) (fits : start + count ≤ size) :
    ∃ next, storeBytes (·.store block) mem start word count = some next := by
  induction count generalizing mem start word with
  | zero => exact ⟨mem, rfl⟩
  | succ n ih =>
    have room : start < size := by omega
    obtain ⟨mid, head⟩ := (Mem.exists_store_iff mem block start (UInt8.ofNat word)).mpr
      ⟨size, allocated, room⟩
    obtain ⟨next, tail⟩ := ih (start := start + 1) (word := word / 256)
      ((Mem.store_blockSize head block).trans allocated) (by omega)
    exact ⟨next, by simpa [storeBytes, head] using tail⟩

theorem storeBytes_load_outside {mem next : Mem} {block other : BlockID}
    {start word count offset : Nat}
    (written : storeBytes (·.store block) mem start word count = some next)
    (outside : other ≠ block ∨ offset < start ∨ start + count ≤ offset) :
    next.load other offset = mem.load other offset := by
  induction count generalizing mem start word with
  | zero =>
    have eq : mem = next := by simpa only [storeBytes, Option.some.injEq] using written
    subst next
    rfl
  | succ n ih =>
    cases head : mem.store block start (UInt8.ofNat word) with
    | none => simp [storeBytes, head] at written
    | some mid =>
      have tail : storeBytes (·.store block) mid (start + 1) (word / 256) n = some next := by
        simpa [storeBytes, head] using written
      have afterHead : other ≠ block ∨ offset ≠ start := by
        rcases outside with neq | low | high
        · exact Or.inl neq
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      have afterTail : other ≠ block ∨ offset < start + 1 ∨ start + 1 + n ≤ offset := by
        rcases outside with neq | low | high
        · exact Or.inl neq
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      exact (ih tail afterTail).trans (Mem.load_store_other head afterHead)

theorem storeBytes_load_inside {mem next : Mem} {block : BlockID} {start word count i : Nat}
    (written : storeBytes (·.store block) mem start word count = some next) (inside : i < count) :
    next.load block (start + i) = some (UInt8.ofNat (word / 256 ^ i)) := by
  induction count generalizing mem start word i with
  | zero => omega
  | succ n ih =>
    cases head : mem.store block start (UInt8.ofNat word) with
    | none => simp [storeBytes, head] at written
    | some mid =>
      have tail : storeBytes (·.store block) mid (start + 1) (word / 256) n = some next := by
        simpa [storeBytes, head] using written
      cases i with
      | zero =>
        rw [Nat.add_zero, Nat.pow_zero, Nat.div_one]
        exact (storeBytes_load_outside tail (Or.inr (Or.inl (Nat.lt_succ_self _)))).trans
          (Mem.load_store_same head)
      | succ i =>
        have rest := ih tail (Nat.lt_of_succ_lt_succ inside)
        simpa [Nat.add_assoc, Nat.add_comm 1 i, Nat.div_div_eq_div_mul, Nat.pow_succ,
          Nat.mul_comm 256] using rest

end Imp

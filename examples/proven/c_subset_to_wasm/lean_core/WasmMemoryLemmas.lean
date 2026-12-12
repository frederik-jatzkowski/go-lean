import internal.passes.cminor2wasm.lean.Spec
import lean_core.ImpByteLemmas

namespace Wasm

private def setByte (mem : ByteArray) (i : Nat) (byte : UInt8) : Option ByteArray :=
  if i < mem.size then some (mem.set! i byte) else none

private theorem setByte_eq_set (mem : ByteArray) (i : Nat) (byte : UInt8) :
    setByte mem i byte = if h : i < mem.size then some (mem.set i byte h) else none := by
  by_cases inside : i < mem.size
  · simp only [setByte, ite_eq_left inside, dite_eq_left inside, Option.some.injEq]
    apply ByteArray.ext
    cases mem with
    | mk data =>
      change i < data.size at inside
      simp only [ByteArray.set!, ByteArray.data_set, Array.set!, Array.setIfInBounds_def,
        dite_eq_left inside]
  · simp [setByte, inside]

private theorem set_at (mem : ByteArray) (i j : Nat) (byte : UInt8) (inside : i < mem.size) :
    (mem.set! i byte)[j]? = if i = j then some byte else mem[j]? := by
  by_cases same : i = j
  · subst j
    have actual : i < (mem.set! i byte).size := by simpa using inside
    rw [getElem?_pos (mem.set! i byte) i actual, ite_eq_left rfl]
    exact congrArg some (ByteArray.getElem_set!_self _ _ _ inside)
  · by_cases readInside : j < mem.size <;>
      simp [readInside, same]

private theorem storeArray_exists {mem : ByteArray} {start word count : Nat}
    (fits : start + count ≤ mem.size) :
    ∃ next, Imp.storeBytes setByte mem start word count = some next := by
  induction count generalizing mem start word with
  | zero => exact ⟨mem, rfl⟩
  | succ n ih =>
    have head : start < mem.size := by omega
    have tail : start + 1 + n ≤ (mem.set! start (UInt8.ofNat word)).size := by
      rw [ByteArray.size_set!]
      omega
    obtain ⟨next, stored⟩ := ih (word := word / 256) tail
    exact ⟨next, by simpa [Imp.storeBytes, setByte, head] using stored⟩

private theorem storeArray_spec {mem next : ByteArray} {start word count : Nat}
    (stored : Imp.storeBytes setByte mem start word count = some next) :
    next.size = mem.size ∧
    (∀ i, i < start ∨ start + count ≤ i → next[i]? = mem[i]?) ∧
    (∀ i, i < count → next[start + i]? = some (UInt8.ofNat (word / 256 ^ i))) := by
  induction count generalizing mem start word with
  | zero =>
    have eq : mem = next := by simpa only [Imp.storeBytes, Option.some.injEq] using stored
    subst next
    exact ⟨rfl, fun _ _ => rfl, fun _ h => by omega⟩
  | succ n ih =>
    by_cases inside : start < mem.size
    · have tail : Imp.storeBytes setByte (mem.set! start (UInt8.ofNat word)) (start + 1)
          (word / 256) n = some next := by
        simpa [Imp.storeBytes, setByte, inside] using stored
      obtain ⟨size, outside, bytes⟩ := ih tail
      refine ⟨size.trans (ByteArray.size_set! ..), ?_, ?_⟩
      · intro i notWritten
        have neq : start ≠ i := by rcases notWritten with h | h <;> omega
        have tailOutside : i < start + 1 ∨ start + 1 + n ≤ i := by
          rcases notWritten with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        exact (outside i tailOutside).trans (by simp [set_at mem start i _ inside, neq])
      · intro i inRange
        cases i with
        | zero =>
          rw [Nat.add_zero, Nat.pow_zero, Nat.div_one]
          exact (outside start (Or.inl (Nat.lt_succ_self _))).trans
            (by simp [set_at mem start start _ inside])
        | succ i =>
          simpa [Nat.add_assoc, Nat.add_comm 1 i, Nat.div_div_eq_div_mul, Nat.pow_succ,
            Nat.mul_comm 256] using bytes i (Nat.lt_of_succ_lt_succ inRange)
    · simp [Imp.storeBytes, setByte, inside] at stored

private theorem writeMemory_eq (value : Value) (mem : ByteArray) (offset : Nat) :
    writeMemory value mem offset =
      match Imp.storeBytes setByte mem offset value.toNat value.ty.bytes with
      | some next => .ok next
      | none => .error .memoryOutOfBounds := by
  unfold writeMemory
  simp only [← setByte_eq_set]
  rfl

theorem writeMemory_exists (value : Value) (mem : ByteArray) (start : Nat)
    (fits : start + value.ty.bytes ≤ mem.size) :
    ∃ next, writeMemory value mem start = .ok next := by
  obtain ⟨next, stored⟩ := storeArray_exists (word := value.toNat) fits
  exact ⟨next, by simp only [writeMemory_eq, stored]⟩

theorem writeMemory_spec {value : Value} {mem next : ByteArray} {start : Nat}
    (written : writeMemory value mem start = .ok next) :
    next.size = mem.size ∧
    (∀ i, i < start ∨ start + value.ty.bytes ≤ i → next[i]? = mem[i]?) ∧
    (∀ i, i < value.ty.bytes → next[start + i]? = some (UInt8.ofNat (value.toNat / 256 ^ i))) := by
  rw [writeMemory_eq] at written
  cases stored : Imp.storeBytes setByte mem start value.toNat value.ty.bytes with
  | none => simp [stored] at written
  | some bytes =>
    simp [stored] at written
    subst next
    exact storeArray_spec stored

theorem readMemory_spec (ty : Ty) (mem : ByteArray) (start : Nat)
    (fits : start + ty.bytes ≤ mem.size) :
    ∃ value, readMemory ty mem start = .ok value ∧ value.ty = ty ∧
      ∀ i, i < ty.bytes → mem[start + i]? = some (UInt8.ofNat (value.toNat / 256 ^ i)) := by
  obtain ⟨word, loaded⟩ := Imp.loadBytes_exists (read := fun i => mem[i]?) (start := start)
    (count := ty.bytes) fun i inside => by
      have atByte : start + i < mem.size := by omega
      exact ⟨mem[start + i], getElem?_pos mem (start + i) atByte⟩
  obtain ⟨range, bytes⟩ := Imp.loadBytes_spec loaded
  have asNat : (ty.int word).toNat = word := by
    cases ty <;>
      simp only [Ty.int, Value.toNat, BitVec.toNat_ofNat] <;> exact Nat.mod_eq_of_lt range
  exact ⟨ty.int word, by simp only [readMemory, loaded], by cases ty <;> rfl, by simpa [asNat]⟩

set_option maxHeartbeats 1000000 in
/-- Subtracting a byte at its place value clears that byte without changing
the other bytes of the i32 word. -/
theorem clearLane_digit (word lane i : Nat) (laneSmall : lane < 4) (indexSmall : i < 4) :
    ((word - (word / 256 ^ lane % 256) * 256 ^ lane) / 256 ^ i) % 256 =
      if lane = i then 0 else word / 256 ^ i % 256 := by
  have lanes : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases lanes with rfl | rfl | rfl | rfl <;>
    rcases indices with rfl | rfl | rfl | rfl <;> simp <;> omega

theorem clearLane_toNat (word : BitVec 32) (lane : Nat) (laneSmall : lane < 4) :
    let factor := BitVec.ofNat 32 (256 ^ lane)
    (word - ((word / factor) % (256 : BitVec 32)) * factor).toNat =
      word.toNat - (word.toNat / 256 ^ lane % 256) * 256 ^ lane := by
  let factor := BitVec.ofNat 32 (256 ^ lane)
  have small : 256 ^ lane < 2 ^ 32 := by
    have lanes : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
    rcases lanes with rfl | rfl | rfl | rfl <;> decide
  have partLe : (word.toNat / 256 ^ lane % 256) * 256 ^ lane ≤ word.toNat :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mod_le ..)) (Nat.div_mul_le_self ..)
  have partNat : (((word / factor) % (256 : BitVec 32)) * factor).toNat =
      (word.toNat / 256 ^ lane % 256) * 256 ^ lane := by
    simp only [factor, BitVec.toNat_mul, BitVec.toNat_umod, BitVec.toNat_udiv,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt partLe word.isLt)
  have partWithin : ((word / factor) % (256 : BitVec 32)) * factor ≤ word :=
    BitVec.le_def.mpr (partNat ▸ partLe)
  change (word - ((word / factor) % (256 : BitVec 32)) * factor).toNat = _
  rw [BitVec.toNat_sub_of_le partWithin, partNat]

/-- The read-modify-write used by frame clearing changes just one byte. -/
theorem clearLane_memory {mem : ByteArray} {start lane : Nat} {word : BitVec 32}
    (laneSmall : lane < 4) (fits : start + 4 ≤ mem.size)
    (read : readMemory .i32 mem start = .ok (.i32 word)) :
    let factor := BitVec.ofNat 32 (256 ^ lane)
    let cleared := word - ((word / factor) % (256 : BitVec 32)) * factor
    ∃ next, writeMemory (.i32 cleared) mem start = .ok next ∧ next.size = mem.size ∧
      ∀ i, next[i]? = if i = start + lane then some 0 else mem[i]? := by
  let factor := BitVec.ofNat 32 (256 ^ lane)
  let cleared := word - ((word / factor) % (256 : BitVec 32)) * factor
  obtain ⟨prior, readPrior, _, priorBytes⟩ := readMemory_spec .i32 mem start fits
  have priorEq : prior = .i32 word := by rw [read] at readPrior; exact (Except.ok.inj readPrior).symm
  subst prior
  obtain ⟨next, stored⟩ := writeMemory_exists (.i32 cleared) mem start fits
  obtain ⟨size, outside, inside⟩ := writeMemory_spec stored
  refine ⟨next, stored, size, ?_⟩
  intro i
  by_cases inWord : start ≤ i ∧ i < start + 4
  · let j := i - start
    have jSmall : j < 4 := by dsimp [j]; omega
    have loc : i = start + j := by dsimp [j]; omega
    have digit := clearLane_digit word.toNat lane j laneSmall jSmall
    have clearedNat : cleared.toNat = word.toNat - (word.toNat / 256 ^ lane % 256) * 256 ^ lane :=
      clearLane_toNat word lane laneSmall
    rw [loc, inside j jSmall]
    change some (UInt8.ofNat (cleared.toNat / 256 ^ j)) =
      if start + j = start + lane then some 0 else mem[start + j]?
    by_cases same : j = lane
    · rw [same, ite_eq_left rfl]
      apply congrArg some
      apply UInt8.toNat_inj.mp
      change (cleared.toNat / 256 ^ lane) % 256 = 0
      rw [clearedNat]
      simpa [same] using digit
    · have different : start + j ≠ start + lane := by omega
      rw [ite_eq_right different, priorBytes j jSmall]
      apply congrArg some
      apply UInt8.toNat_inj.mp
      change (cleared.toNat / 256 ^ j) % 256 = (word.toNat / 256 ^ j) % 256
      rw [clearedNat]
      simpa [Ne.symm same] using digit
  · have offWord : i < start ∨ start + (Value.i32 cleared).ty.bytes ≤ i := by
      change i < start ∨ start + 4 ≤ i
      omega
    have different : i ≠ start + lane := by omega
    rw [ite_eq_right different, outside i offWord]

end Wasm

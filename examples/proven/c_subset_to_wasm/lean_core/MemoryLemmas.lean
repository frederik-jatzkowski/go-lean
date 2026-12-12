import lean_core.Memory

namespace Core.Mem

/-- The allocated size, including zero-sized blocks. -/
def blockSize (mem : Mem) (block : BlockID) : Option Nat :=
  mem.blocks[block]?.map ByteArray.size

/-- Every allocated block precedes the next fresh block identifier. -/
def WellFormed (mem : Mem) : Prop :=
  ∀ block bytes, mem.blocks[block]? = some bytes → block < mem.nextBlock

@[simp] theorem empty_wellFormed : empty.WellFormed := by
  intro block bytes found
  simp [empty] at found

private theorem alloc_lookup_same (mem : Mem) (size : Nat) :
    (mem.alloc size).2.blocks[(mem.alloc size).1]? = some ⟨Array.replicate size 0⟩ := by
  simp [alloc]

private theorem alloc_lookup_other (mem : Mem) (size : Nat) {block : BlockID}
    (different : block ≠ (mem.alloc size).1) :
    (mem.alloc size).2.blocks[block]? = mem.blocks[block]? := by
  simp [alloc] at different
  have compareDifferent : compare mem.nextBlock block ≠ .eq := by
    intro eq
    exact different (Nat.compare_eq_eq.mp eq).symm
  simp [alloc, Std.TreeMap.getElem?_insert, compareDifferent]

theorem alloc_wellFormed {mem : Mem} (wf : mem.WellFormed) (size : Nat) :
    (mem.alloc size).2.WellFormed := by
  intro block bytes found
  by_cases same : block = (mem.alloc size).1
  · simp [same, alloc]
  · rw [alloc_lookup_other mem size same] at found
    simp only [alloc]
    exact Nat.lt_trans (wf block bytes found) (Nat.lt_succ_self _)

theorem alloc_fresh {mem : Mem} (wf : mem.WellFormed) (size : Nat) :
    mem.blockSize (mem.alloc size).1 = none := by
  rw [blockSize, Option.map_eq_none_iff]
  cases found : mem.blocks[(mem.alloc size).1]? with
  | none => rfl
  | some bytes =>
    have impossible := wf _ bytes found
    simp [alloc] at impossible

theorem alloc_blockSize_same (mem : Mem) (size : Nat) :
    (mem.alloc size).2.blockSize (mem.alloc size).1 = some size := by
  simp [blockSize, alloc_lookup_same, ByteArray.size]

theorem alloc_blockSize_other (mem : Mem) (size : Nat) {block : BlockID}
    (different : block ≠ (mem.alloc size).1) :
    (mem.alloc size).2.blockSize block = mem.blockSize block := by
  simp only [blockSize, alloc_lookup_other mem size different]

theorem alloc_load_same (mem : Mem) (size offset : Nat) :
    (mem.alloc size).2.load (mem.alloc size).1 offset =
      if offset < size then some 0 else none := by
  unfold load
  rw [alloc_lookup_same]
  change (⟨Array.replicate size 0⟩ : ByteArray)[offset]? = _
  simp only [getElem?_def, ByteArray.size, Array.size_replicate,
    ByteArray.getElem_eq_getElem_data, Array.getElem_replicate, dite_eq_ite]

theorem alloc_load_other (mem : Mem) (size : Nat) {block : BlockID}
    (different : block ≠ (mem.alloc size).1) (offset : Offset) :
    (mem.alloc size).2.load block offset = mem.load block offset := by
  simp only [load, alloc_lookup_other mem size different]

theorem exists_load_iff (mem : Mem) (block : BlockID) (offset : Offset) :
    (∃ byte, mem.load block offset = some byte) ↔
      ∃ size, mem.blockSize block = some size ∧ offset < size := by
  cases found : mem.blocks[block]? with
  | none => simp [load, blockSize, found]
  | some bytes =>
    by_cases inBounds : offset < bytes.size <;>
      simp [load, blockSize, found, getElem?_def, inBounds]

theorem exists_store_iff (mem : Mem) (block : BlockID) (offset : Offset) (byte : UInt8) :
    (∃ next, mem.store block offset byte = some next) ↔
      ∃ size, mem.blockSize block = some size ∧ offset < size := by
  cases found : mem.blocks[block]? with
  | none => simp [store, blockSize, found]
  | some bytes =>
    by_cases inBounds : offset < bytes.size <;>
      simp [store, blockSize, found, inBounds]

theorem store_blockSize {mem next : Mem} {block : BlockID} {offset : Offset} {byte : UInt8}
    (stored : mem.store block offset byte = some next) (other : BlockID) :
    next.blockSize other = mem.blockSize other := by
  unfold store at stored
  cases found : mem.blocks[block]? with
  | none => simp [found] at stored
  | some bytes =>
    by_cases inBounds : offset < bytes.size
    · simp [found, inBounds] at stored
      subst next
      by_cases same : other = block
      · subst other
        simp [blockSize, found]
      · have compareDifferent : compare block other ≠ .eq := by
          intro eq
          exact same (Nat.compare_eq_eq.mp eq).symm
        simp [blockSize, Std.TreeMap.getElem?_insert, compareDifferent]
    · simp [found, inBounds] at stored

theorem store_wellFormed {mem next : Mem} {block : BlockID} {offset : Offset} {byte : UInt8}
    (wf : mem.WellFormed) (stored : mem.store block offset byte = some next) : next.WellFormed := by
  have sameNext : next.nextBlock = mem.nextBlock := by
    unfold store at stored
    cases found : mem.blocks[block]? with
    | none => simp [found] at stored
    | some bytes =>
      by_cases inBounds : offset < bytes.size
      · simp [found, inBounds] at stored
        subst next
        rfl
      · simp [found, inBounds] at stored
  intro other bytes found
  rw [sameNext]
  have size := store_blockSize stored other
  rw [blockSize, blockSize, found] at size
  cases old : mem.blocks[other]? with
  | none => simp [old] at size
  | some original => exact wf other original old

end Core.Mem

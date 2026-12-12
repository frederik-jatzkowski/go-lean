import internal.passes.cminor2wasm.lean.MemoryCorrespondence

namespace CminorToWasm

open Core Imp

def extendBases (bases : Bases) (block : BlockID) (base : Nat) : Bases :=
  fun key => if key = block then some base else bases key

def FrameSizes (frames : List (BlockID × Nat)) (bases : Bases) (mem : Mem) : Prop :=
  ∀ block base, bases block = some base →
    ∃ size, (block, size) ∈ frames ∧ mem.blockSize block = some size

theorem StackLayout.push {start frames limit bases}
    (layout : StackLayout start frames limit bases) (block size : Nat)
    (fresh : bases block = none) :
    StackLayout start (frames ++ [(block, size)]) (limit + size) (extendBases bases block limit) := by
  induction layout with
  | nil => exact .cons .nil rfl
  | @cons base width rest limit bases head tail headFresh ih =>
    have different : block ≠ head := by
      intro eq
      subst block
      simp at fresh
    have tailFresh : bases block = none := by simpa [different] using fresh
    have newHeadFresh : extendBases bases block limit head = none := by
      simp [extendBases, Ne.symm different, headFresh]
    have pushed := StackLayout.cons (ih tailFresh) newHeadFresh
    have same : (fun k => if k = head then some base else extendBases bases block limit k) =
        extendBases (fun k => if k = head then some base else bases k) block limit := by
      funext k
      by_cases eq : k = block
      · subst k
        simp [extendBases, different]
      · simp [extendBases, eq]
    exact same ▸ pushed

theorem Represents.mono {old new : Bases} {src : Value} {target : Wasm.Value}
    (keep : ∀ b a, old b = some a → new b = some a)
    (same : Represents old src target) : Represents new src target := by
  cases same with
  | word n => exact .word n
  | undef => exact .undef
  | pointer found => exact .pointer (keep _ _ found)

theorem frameSizes_store {frames bases mem next block offset} {word : Word}
    (sizes : FrameSizes frames bases mem)
    (written : storeWord mem (.Vptr block offset) (.Vint word) = some next) :
    FrameSizes frames bases next := by
  change storeBytes (·.store block) mem offset word.toNat 8 = some next at written
  intro b base found
  obtain ⟨len, member, sized⟩ := sizes b base found
  exact ⟨len, member, ((storeBytes_shape written).1 b).trans sized⟩

theorem alloc_block_unmapped {frames bases mem} (sizes : FrameSizes frames bases mem)
    (wf : Mem.WellFormed mem) (size : Nat) : bases (mem.alloc size).1 = none := by
  cases found : bases (mem.alloc size).1 with
  | none => rfl
  | some addr =>
    obtain ⟨_, _, allocated⟩ := sizes _ addr found
    rw [Mem.alloc_fresh wf size] at allocated
    contradiction

theorem allocation_agrees {frames bases mem limit} {before after : ByteArray}
    (layout : StackLayout 0 frames limit bases) (sizes : FrameSizes frames bases mem)
    (wf : Mem.WellFormed mem) (agree : MemoryAgrees bases mem before) (size : Nat)
    (cleared : ∀ i, after[i]? = if limit ≤ i ∧ i < limit + size then some 0 else before[i]?) :
    let block := (mem.alloc size).1
    let allocated := (mem.alloc size).2
    let newBases := extendBases bases block limit
    StackLayout 0 (frames ++ [(block, size)]) (limit + size) newBases ∧
    FrameSizes (frames ++ [(block, size)]) newBases allocated ∧
    MemoryAgrees newBases allocated after := by
  let block := (mem.alloc size).1
  refine ⟨layout.push block size (alloc_block_unmapped sizes wf size), ?_, ?_⟩
  · intro b addr found
    change extendBases bases block limit b = some addr at found
    by_cases same : b = block
    · subst b
      exact ⟨size, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), Mem.alloc_blockSize_same mem size⟩
    · have old : bases b = some addr := by simpa [extendBases, same] using found
      obtain ⟨n, member, sized⟩ := sizes b addr old
      exact ⟨n, List.mem_append.mpr (Or.inl member), (Mem.alloc_blockSize_other mem size same).trans sized⟩
  · intro b addr i byte found load
    change Nat at i
    change extendBases bases block limit b = some addr at found
    by_cases same : b = block
    · subst b
      have eq : limit = addr := by simpa [extendBases] using found
      subst addr
      change (mem.alloc size).2.load (mem.alloc size).1 i = some byte at load
      rw [Mem.alloc_load_same] at load
      by_cases fits : i < size
      · have byteZero : byte = 0 := by simpa [fits] using load.symm
        subst byte
        rw [cleared, ite_eq_left (by omega)]
      · simp [fits] at load
    · have old : bases b = some addr := by simpa [extendBases, same] using found
      rw [Mem.alloc_load_other mem size same] at load
      obtain ⟨n, member, sized⟩ := sizes b addr old
      obtain ⟨actual, eq, less⟩ := (Mem.exists_load_iff mem b i).mp ⟨byte, load⟩
      have eqSize := Option.some.inj (eq.symm.trans sized)
      subst actual
      have upper := (layout_block_bounds layout member old).2
      have within : i < n := less
      have below : addr + i < limit := by omega
      rw [cleared, ite_eq_right (fun h => (Nat.not_le_of_lt below) h.1)]
      exact agree b addr i byte old load

theorem StackLayout.pop {start frames limit bases block size}
    (layout : StackLayout start (frames ++ [(block, size)]) limit bases) :
    ∃ prior base, StackLayout start frames base prior ∧ prior block = none ∧
      bases = extendBases prior block base ∧ limit = base + size := by
  induction frames generalizing start limit bases with
  | nil =>
    cases layout with
    | cons rest _ =>
      cases rest
      exact ⟨_, start, .nil, rfl, rfl, rfl⟩
  | cons frame frames ih =>
    obtain ⟨head, bytes⟩ := frame
    cases layout with
    | cons tail fresh =>
      obtain ⟨prior, base, oldLayout, newFresh, maps, last⟩ := ih tail
      subst_vars
      have different : head ≠ block := by
        intro same
        subst head
        simp [extendBases] at fresh
      have oldFresh : prior head = none := by simpa [extendBases, different] using fresh
      let restored : Bases := fun k => if k = head then some start else prior k
      refine ⟨restored, base, .cons oldLayout oldFresh, ?_, ?_, rfl⟩
      · simp [restored, Ne.symm different, newFresh]
      · funext k
        by_cases eq : k = block
        · subst k
          simp [restored, extendBases, Ne.symm different]
        · simp [restored, extendBases, eq]

theorem frameAgreement_pop {frames prior mem target block base size}
    (fresh : prior block = none)
    (sizes : FrameSizes (frames ++ [(block, size)]) (extendBases prior block base) mem)
    (agree : MemoryAgrees (extendBases prior block base) mem target) :
    FrameSizes frames prior mem ∧ MemoryAgrees prior mem target := by
  have different {b addr} (mapped : prior b = some addr) : b ≠ block := by
    intro same
    subst b
    rw [fresh] at mapped
    contradiction
  refine ⟨?_, ?_⟩
  · intro b addr found
    have neq := different found
    have still : extendBases prior block base b = some addr := by simp [extendBases, neq, found]
    obtain ⟨n, member, sized⟩ := sizes b addr still
    rcases List.mem_append.mp member with older | popped
    · exact ⟨n, older, sized⟩
    · exact (neq (congrArg Prod.fst (List.mem_singleton.mp popped))).elim
  · intro b addr offset byte mapped loaded
    have still : extendBases prior block base b = some addr := by
      simp [extendBases, different mapped, mapped]
    exact agree b addr offset byte still loaded

end CminorToWasm

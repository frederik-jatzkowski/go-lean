import internal.passes.clight2cminor.lean.Store

namespace ClightToCminor

open Core Imp

/-- Objects named in a source activation have the offsets assigned by its frame layout. -/
def ObjectsRel (rs : List Region) (target : BlockID) (base : Nat)
    (objects : List (Id × Nat)) (bindings : List (Id × BlockID)) : Prop :=
  ∀ id block, bindings.find? (fun ob => ob.1 == id) = some (id, block) →
    ∃ r ∈ rs, r.source = block ∧ r.target = target ∧
      objectRange id base objects = some (r.base, r.size)

theorem ObjectsRel.mono {rs qs target base objects bindings}
    (sub : ∀ r ∈ rs, r ∈ qs) (h : ObjectsRel rs target base objects bindings) :
    ObjectsRel qs target base objects bindings := by
  intro id block found
  obtain ⟨r, hr, hs, ht, hoff⟩ := h id block found
  exact ⟨r, sub r hr, hs, ht, hoff⟩

private theorem target_alloc_other {rs m n} (mem : MemoryRel rs m n) (size : Nat)
    {r : Region} (member : r ∈ rs) : r.target ≠ (n.alloc size).fst := by
  obtain ⟨cap, hcap, _⟩ := mem.targetSize r member
  intro eq
  rw [eq, Mem.alloc_fresh mem.targetWellFormed] at hcap
  cases hcap

private theorem target_alloc {rs m n} (mem : MemoryRel rs m n) (size : Nat) :
    MemoryRel rs m (n.alloc size).snd := by
  refine ⟨mem.sourceWellFormed, Mem.alloc_wellFormed mem.targetWellFormed size,
    mem.sourceSize, ?_, ?_, mem.unique, mem.disjoint⟩
  · intro r hr
    rw [Mem.alloc_blockSize_other n size (target_alloc_other mem size hr)]
    exact mem.targetSize r hr
  · intro r hr i hi
    rw [Mem.alloc_load_other n size (target_alloc_other mem size hr)]
    exact mem.read r hr i hi

private def Prefix (rs : List Region) (target : BlockID) (base : Nat) : Prop :=
  ∀ r ∈ rs, r.target = target → r.base + r.size ≤ base

private theorem extend_region {rs m n} (mem : MemoryRel rs m n)
    {target : BlockID} {base size cap : Nat} (earlier : Prefix rs target base)
    (targetSize : n.blockSize target = some cap) (fits : base + size ≤ cap)
    (zeros : ∀ k, base ≤ k → k < base + size → n.load target k = some 0) :
    MemoryRel (⟨(m.alloc size).fst, target, base, size⟩ :: rs) (m.alloc size).snd n := by
  let row : Region := ⟨(m.alloc size).fst, target, base, size⟩
  have fresh : ∀ r ∈ rs, r.source ≠ row.source := by
    intro r hr eq
    have old := mem.sourceSize r hr
    rw [eq] at old
    have empty := Mem.alloc_fresh mem.sourceWellFormed size
    change m.blockSize row.source = none at empty
    rw [empty] at old
    cases old
  change MemoryRel (row :: rs) (m.alloc size).snd n
  refine ⟨Mem.alloc_wellFormed mem.sourceWellFormed size, mem.targetWellFormed,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with eq | hold
    · subst r
      exact Mem.alloc_blockSize_same m size
    · rw [Mem.alloc_blockSize_other m size (fresh r hold)]
      exact mem.sourceSize r hold
  · intro r hr
    rcases List.mem_cons.mp hr with eq | hold
    · subst r
      exact ⟨cap, targetSize, fits⟩
    · exact mem.targetSize r hold
  · intro r hr i hi
    rcases List.mem_cons.mp hr with eq | hold
    · subst r
      change i < size at hi
      rw [Mem.alloc_load_same, ite_eq_left hi]
      exact (zeros (base + i) (by omega) (by omega)).symm
    · rw [Mem.alloc_load_other m size (fresh r hold)]
      exact mem.read r hold i hi
  · intro r hr q hq same
    rcases List.mem_cons.mp hr with er | ore <;> rcases List.mem_cons.mp hq with eq | oq
    · exact er.trans eq.symm
    · subst r
      exact False.elim (fresh q oq same.symm)
    · subst q
      exact False.elim (fresh r ore same)
    · exact mem.unique r ore q oq same
  · intro r hr q hq ne same
    rcases List.mem_cons.mp hr with er | ore <;> rcases List.mem_cons.mp hq with eq | oq
    · exact False.elim (ne (er.trans eq.symm))
    · subst r
      exact .inr (earlier q oq same.symm)
    · subst q
      exact .inl (earlier r ore same)
    · exact mem.disjoint r ore q oq ne same

private theorem prefix_extend {rs : List Region} {target : BlockID} {base size : Nat}
    (m : Mem) (earlier : Prefix rs target base) :
    Prefix (⟨(m.alloc size).fst, target, base, size⟩ :: rs) target (base + size) := by
  intro r hr ht
  rcases List.mem_cons.mp hr with eq | hold
  · rw [eq]
    exact Nat.le_refl _
  · have := earlier r hold ht
    omega

private theorem alloc_objects {rs m n} (mem : MemoryRel rs m n)
    {target : BlockID} {base cap : Nat} (objects : List (Id × Nat))
    (earlier : Prefix rs target base) (targetSize : n.blockSize target = some cap)
    (fits : base + frameBytes objects ≤ cap)
    (zeros : ∀ k, base ≤ k → k < base + frameBytes objects → n.load target k = some 0) :
    ∃ qs, (∀ r ∈ rs, r ∈ qs) ∧ MemoryRel qs (Clight.allocateObjects m objects).2 n ∧
      ObjectsRel qs target base objects (Clight.allocateObjects m objects).1 := by
  induction objects generalizing rs m base with
  | nil =>
    exact ⟨rs, fun _ h => h, mem, by simp [ObjectsRel, Clight.allocateObjects]⟩
  | cons ob tail ih =>
    obtain ⟨key, size⟩ := ob
    let row : Region := ⟨(m.alloc size).fst, target, base, size⟩
    have eq : frameBytes ((key, size) :: tail) = size + frameBytes tail := rfl
    rw [eq] at fits zeros
    have ext := extend_region mem earlier targetSize (size := size)
      (by omega) (fun k lo hi => zeros k lo (by omega))
    obtain ⟨qs, sub, memory, related⟩ :=
      ih ext (prefix_extend m earlier) (by omega)
        (fun k lo hi => zeros k (by omega) (by omega))
    refine ⟨qs, fun r hr => sub r (List.mem_cons_of_mem _ hr), memory, ?_⟩
    intro id block found
    change List.find? _ ((key, row.source) ::
      (Clight.allocateObjects (m.alloc size).snd tail).1) = some (id, block) at found
    by_cases id_eq : id = key
    · subst id
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
        true_and] at found
      subst block
      exact ⟨row, sub row (List.mem_cons_self ..), rfl, rfl, by simp [objectRange, row]⟩
    · have hp : (key == id) = false := by simp [Ne.symm id_eq]
      simp only [List.find?_cons, hp] at found
      obtain ⟨r, hr, hs, ht, offset⟩ := related id block found
      exact ⟨r, hr, hs, ht, by simpa [objectRange, id_eq] using offset⟩

/-- A fresh target frame extends the injection for every source object of a call. -/
theorem alloc_frame {rs m n} (mem : MemoryRel rs m n) (objects : List (Id × Nat)) :
    let a := n.alloc (frameBytes objects)
    ∃ qs, (∀ r ∈ rs, r ∈ qs) ∧ MemoryRel qs (Clight.allocateObjects m objects).2 a.2 ∧
      ObjectsRel qs a.1 0 objects (Clight.allocateObjects m objects).1 := by
  let bytes := frameBytes objects
  have hp : Prefix rs (n.alloc bytes).fst 0 :=
    fun r hr eq => False.elim (target_alloc_other mem bytes hr eq)
  refine alloc_objects (target_alloc mem bytes) objects hp (Mem.alloc_blockSize_same n bytes)
    (by omega) ?_
  intro k _ h
  rw [Mem.alloc_load_same, ite_eq_left (by simpa using h)]

end ClightToCminor

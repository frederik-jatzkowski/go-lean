import internal.passes.clight2cminor.lean.Eval
import lean_core.ImpByteLemmas

namespace ClightToCminor

open Core Imp

private theorem store_region_byte {rs : List Region} {m m' n : Mem} (mem : MemoryRel rs m n)
    {r : Region} (member : r ∈ rs) {i : Nat} {byte : UInt8}
    (write : m.store r.source i byte = some m') :
    ∃ n', n.store r.target (r.base + i) byte = some n' ∧ MemoryRel rs m' n' := by
  obtain ⟨len, hlen, hi⟩ := (Mem.exists_store_iff ..).mp ⟨m', write⟩
  have eq : len = r.size := Option.some.inj (hlen.symm.trans (mem.sourceSize r member))
  subst len
  change i < r.size at hi
  obtain ⟨cap, hcap, fits⟩ := mem.targetSize r member
  obtain ⟨n', targetWrite⟩ := (Mem.exists_store_iff n r.target (r.base + i) byte).mpr
    ⟨cap, hcap, by change r.base + i < cap; omega⟩
  refine ⟨n', targetWrite, ⟨Mem.store_wellFormed mem.sourceWellFormed write,
    Mem.store_wellFormed mem.targetWellFormed targetWrite, ?_, ?_, ?_, mem.unique, mem.disjoint⟩⟩
  · intro q hq
    rw [Mem.store_blockSize write]
    exact mem.sourceSize q hq
  · intro q hq
    rw [Mem.store_blockSize targetWrite]
    exact mem.targetSize q hq
  · intro q hq j hj
    by_cases same : q = r
    · subst q
      by_cases ji : j = i
      · subst j
        rw [Mem.load_store_same write, Mem.load_store_same targetWrite]
      · have shift : r.base + j ≠ r.base + i := by omega
        rw [Mem.load_store_other write (.inr ji),
          Mem.load_store_other targetWrite (.inr shift)]
        exact mem.read r member j hj
    · have hsource : q.source ≠ r.source := fun he => same (mem.unique q hq r member he)
      have htarget : q.target ≠ r.target ∨ q.base + j ≠ r.base + i := by
        by_cases he : q.target = r.target
        · rcases mem.disjoint q hq r member same he with h | h <;> exact .inr (by omega)
        · exact .inl he
      rw [Mem.load_store_other write (.inl hsource), Mem.load_store_other targetWrite htarget]
      exact mem.read q hq j hj

theorem storeWord_rel {rs : List Region} {m m' n : Mem} (mem : MemoryRel rs m n)
    {v w value result} (ptr : ValueRel rs v w) (word : ValueRel rs value result)
    (write : storeWord m v value = some m') :
    ∃ n', storeWord n w result = some n' ∧ MemoryRel rs m' n' := by
  cases ptr with
  | int _ => simp [storeWord] at write
  | undef => simp [storeWord] at write
  | ptr member i =>
    rename_i r
    cases word with
    | undef => simp [storeWord] at write
    | ptr _ _ => simp [storeWord] at write
    | int bits =>
      simp only [storeWord] at write ⊢
      refine storeBytes_simulates (a := i) (b := r.base + i) (left := fun x => x.store r.source)
        (right := fun x => x.store r.target) ?_ mem write
      intro j _ x x' y byte related written
      obtain ⟨y', hy, hrel⟩ := store_region_byte related member written
      exact ⟨y', by simpa [Nat.add_assoc] using hy, hrel⟩

end ClightToCminor

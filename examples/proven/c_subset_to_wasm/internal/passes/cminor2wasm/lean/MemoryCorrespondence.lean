import internal.passes.cminor2wasm.lean.Expressions
import lean_core.WasmMemoryLemmas

namespace CminorToWasm

open Core Imp

theorem layout_block_bounds {start frames limit bases b size addr}
    (layout : StackLayout start frames limit bases) (member : (b, size) ∈ frames)
    (mapped : bases b = some addr) : start ≤ addr ∧ addr + size ≤ limit := by
  obtain ⟨a, found, lower, upper⟩ := layout_block layout member
  have eq := Option.some.inj (mapped.symm.trans found)
  subst a
  exact ⟨lower, upper⟩

theorem layout_disjoint {start frames limit bases b c bsize csize baddr caddr}
    (layout : StackLayout start frames limit bases) (different : b ≠ c)
    (bMember : (b, bsize) ∈ frames) (cMember : (c, csize) ∈ frames)
    (bMapped : bases b = some baddr) (cMapped : bases c = some caddr) :
    baddr + bsize ≤ caddr ∨ caddr + csize ≤ baddr := by
  induction layout with
  | nil => simp at bMember
  | @cons start size tail limit bases head rest fresh ih =>
    simp only [List.mem_cons] at bMember cMember
    have mappedTail {key length address} (member : (key, length) ∈ tail)
        (mapped : (if key = head then some start else bases key) = some address) :
        bases key = some address := by
      obtain ⟨actual, found, _, _⟩ := layout_block rest member
      have neq : key ≠ head := by
        intro same
        subst key
        rw [fresh] at found
        contradiction
      simpa [neq] using mapped
    rcases bMember with beq | inTail
    · cases beq
      have eq : start = baddr := by simpa using bMapped
      subst baddr
      rcases cMember with ceq | cTail
      · cases ceq
        exact (different rfl).elim
      · exact Or.inl (layout_block_bounds rest cTail (mappedTail cTail cMapped)).1
    · rcases cMember with ceq | cTail
      · cases ceq
        have eq : start = caddr := by simpa using cMapped
        subst caddr
        exact Or.inr (layout_block_bounds rest inTail (mappedTail inTail bMapped)).1
      · exact ih inTail cTail (mappedTail inTail bMapped) (mappedTail cTail cMapped)

/-- The source block and its packed Wasm slice remain in agreement after a
word store. Every other live block retains its previous bytes. -/
theorem MemoryAgrees.store {bases : Bases} {mem updated : Mem} {target : ByteArray}
    {frames : List (BlockID × Nat)} {limit block base offset : Nat} {n : Word}
    (agree : MemoryAgrees bases mem target) (layout : StackLayout 0 frames limit bases)
    (sizes : ∀ b addr, bases b = some addr →
      ∃ size, (b, size) ∈ frames ∧ mem.blockSize b = some size)
    (limitFits : limit ≤ target.size) (memoryFits : target.size ≤ 2 ^ 32)
    (mapped : bases block = some base)
    (stored : storeWord mem (.Vptr block offset) (.Vint n) = some updated) :
    base + offset < 2 ^ 32 ∧ ∃ next, Wasm.writeMemory (.i64 n) target (base + offset) = .ok next ∧
      next.size = target.size ∧ MemoryAgrees bases updated next := by
  change storeBytes (·.store block) mem offset n.toNat 8 = some updated at stored
  obtain ⟨length, member, sized⟩ := sizes block base mapped
  have fits : offset + 8 ≤ length := storeBytes_bounds sized (by decide) stored
  have up := (layout_block_bounds layout member mapped).2
  have targetFits : base + offset + 8 ≤ target.size := by omega
  have addressFits : base + offset < 2 ^ 32 := by omega
  obtain ⟨next, written⟩ := Wasm.writeMemory_exists (.i64 n) target (base + offset) targetFits
  obtain ⟨nextSize, outside, inside⟩ := Wasm.writeMemory_spec written
  refine ⟨addressFits, next, written, nextSize, ?_⟩
  intro b a i byte found read
  change Nat at i
  have preserve (srcOutside : b ≠ block ∨ i < offset ∨ offset + 8 ≤ i)
      (tgtOutside : a + i < base + offset ∨ base + offset + 8 ≤ a + i) :
      next[a + i]? = some byte := by
    rw [outside _ tgtOutside]
    exact agree b a i byte found ((storeBytes_load_outside stored srcOutside).symm.trans read)
  by_cases sameBlock : b = block
  · subst b
    have sameBase := Option.some.inj (found.symm.trans mapped)
    subst a
    by_cases inWord : offset ≤ i ∧ i < offset + 8
    · let j := i - offset
      have small : j < 8 := by dsimp [j]; omega
      have loc : i = offset + j := by dsimp [j]; omega
      rw [loc] at read ⊢
      rw [← Nat.add_assoc, inside j small]
      change some (UInt8.ofNat (n.toNat / 256 ^ j)) = some byte
      rw [← storeBytes_load_inside stored small, read]
    · exact preserve (Or.inr (by omega)) (by omega)
  · obtain ⟨width, otherMember, otherSized⟩ := sizes b a found
    have otherNewSize := ((storeBytes_shape stored).1 b).trans otherSized
    obtain ⟨actual, eq, less⟩ := (Mem.exists_load_iff updated b i).mp ⟨byte, read⟩
    have eqSize := Option.some.inj (eq.symm.trans otherNewSize)
    subst actual
    have iFits : i < width := less
    have separate := layout_disjoint layout sameBlock otherMember member found mapped
    exact preserve (Or.inl sameBlock) (by rcases separate with h | h <;> omega)

end CminorToWasm

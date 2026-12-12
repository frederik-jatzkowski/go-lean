import internal.passes.cminor2wasm.lean.Bridge
import lean_core.MemoryLemmas

namespace CminorToWasm

/-- Each addressable source block has a base in the target shadow stack. -/
abbrev Bases := Core.BlockID → Option Nat

/-- Abstract pointers retain their block provenance in Cminor. The target word
holds the corresponding linear address modulo the width of an i64. -/
inductive Represents (bases : Bases) : Core.Value → Wasm.Value → Prop where
  | word (n) : Represents bases (.Vint n) (.i64 n)
  | pointer {block offset base} : bases block = some base →
      Represents bases (.Vptr block offset) (.i64 (BitVec.ofNat 64 (base + offset)))
  | undef : Represents bases .Vundef (.i64 0)

/-- Source activation blocks occupy consecutive slices, oldest activation first. -/
inductive StackLayout : Nat → List (Core.BlockID × Nat) → Nat → Bases → Prop where
  | nil : StackLayout base [] base (fun _ => none)
  | cons : StackLayout (base + size) rest limit bases →
      bases block = none →
      StackLayout base ((block, size) :: rest) limit
        (fun queried => if queried = block then some base else bases queried)

/-- Target bytes agree with every currently live source block. -/
def MemoryAgrees (bases : Bases) (mem : Core.Mem) (bytes : ByteArray) : Prop :=
  ∀ block base offset byte,
    bases block = some base → mem.load block offset = some byte →
    bytes[base + offset]? = some byte

theorem layout_limit {base frames limit bases}
    (h : StackLayout base frames limit bases) :
    limit = base + (frames.map Prod.snd).sum := by
  induction h with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_assoc]

theorem layout_block {base frames limit bases block size}
    (layout : StackLayout base frames limit bases) (h : (block, size) ∈ frames) :
    ∃ address, bases block = some address ∧ base ≤ address ∧ address + size ≤ limit := by
  induction layout with
  | nil => simp at h
  | @cons base size' rest limit bases block' tail fresh ih =>
    simp only [List.mem_cons] at h
    rcases h with equal | h
    · cases equal
      refine ⟨base, by simp, Nat.le_refl _, ?_⟩
      rw [layout_limit tail]
      exact Nat.le_add_right _ _
    · obtain ⟨addr, found, lower, upper⟩ := ih h
      have neq : block ≠ block' := by
        intro same
        subst block'
        rw [fresh] at found
        contradiction
      exact ⟨addr, by simp [neq, found], Nat.le_trans (Nat.le_add_right _ _) lower, upper⟩

end CminorToWasm

import internal.passes.clight2cminor.lean.Layout
import lean_core.MemoryLemmas

namespace ClightToCminor

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/clight2cminor» (frameLayout)

/-- Each source object occupies a contiguous byte range in a target frame. -/
structure Region where
  source : BlockID
  target : BlockID
  base : Nat
  size : Nat

/-- Source objects retain their byte contents and occupy disjoint target ranges. -/
structure MemoryRel (regions : List Region) (m n : Mem) : Prop where
  sourceWellFormed : m.WellFormed
  targetWellFormed : n.WellFormed
  sourceSize : ∀ r ∈ regions, m.blockSize r.source = some r.size
  targetSize : ∀ r ∈ regions, ∃ len, n.blockSize r.target = some len ∧ r.base + r.size ≤ len
  read : ∀ r ∈ regions, ∀ i < r.size, m.load r.source i = n.load r.target (r.base + i)
  unique : ∀ r ∈ regions, ∀ q ∈ regions, r.source = q.source → r = q
  disjoint : ∀ r ∈ regions, ∀ q ∈ regions, r ≠ q → r.target = q.target →
    r.base + r.size ≤ q.base ∨ q.base + q.size ≤ r.base

/-- Pointer translation adds the object base and preserves its displacement. -/
inductive ValueRel (regions : List Region) : Value → Value → Prop where
  | int (word : Word) : ValueRel regions (.Vint word) (.Vint word)
  | undef : ValueRel regions .Vundef .Vundef
  | ptr {r : Region} (member : r ∈ regions) (i : Nat) :
    ValueRel regions (.Vptr r.source i) (.Vptr r.target (r.base + i))

inductive ListRel (rel : A → B → Prop) : List A → List B → Prop where
  | nil : ListRel rel [] []
  | cons : rel a b → ListRel rel as bs → ListRel rel (a :: as) (b :: bs)

theorem ListRel.mono {rel rel' : A → B → Prop} (impl : ∀ a b, rel a b → rel' a b)
    {as bs} (h : ListRel rel as bs) : ListRel rel' as bs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (impl _ _ h) ih

theorem ValueRel.mono {rs qs : List Region} (sub : ∀ r ∈ rs, r ∈ qs)
    {v w} (h : ValueRel rs v w) : ValueRel qs v w := by
  cases h with
  | int n => exact .int n
  | undef => exact .undef
  | ptr mem i => exact .ptr (sub _ mem) i

def EnvRel (rs : List Region) : Env → Env → Prop :=
  ListRel (fun a b => a.1 = b.1 ∧ ValueRel rs a.2 b.2)

theorem get_rel {rs : List Region} {ρ σ : Env} (h : EnvRel rs ρ σ)
    (id : Id) {v} (hg : Imp.get ρ id = some v) :
    ∃ w, Imp.get σ id = some w ∧ ValueRel rs v w := by
  induction h with
  | nil => simp [Imp.get] at hg
  | cons hh _ ih =>
    obtain ⟨eq, values⟩ := hh
    simp only [Imp.get, List.find?_cons] at hg ⊢
    rw [← eq]
    cases test : (_ == id)
    · rw [test] at hg
      exact ih hg
    · rw [test] at hg
      have hv : _ = v := Option.some.inj hg
      exact ⟨_, rfl, hv ▸ values⟩

private theorem map_env_rel {rs : List Region} {ρ σ : Env} (h : EnvRel rs ρ σ)
    {v w} (val : ValueRel rs v w) (id : Id) :
    EnvRel rs (ρ.map fun e => if e.1 == id then (id, v) else e)
      (σ.map fun e => if e.1 == id then (id, w) else e) := by
  induction h with
  | nil => exact .nil
  | cons hh _ ih =>
    obtain ⟨eq, old⟩ := hh
    simp only [List.map_cons]
    rw [← eq]
    split
    · exact .cons ⟨rfl, val⟩ ih
    · exact .cons ⟨eq, old⟩ ih

theorem set_rel {rs : List Region} {ρ σ ρ' : Env} (h : EnvRel rs ρ σ)
    {v w} (val : ValueRel rs v w) {id} (hs : Imp.set ρ id v = some ρ') :
    ∃ σ', Imp.set σ id w = some σ' ∧ EnvRel rs ρ' σ' := by
  unfold Imp.set at hs ⊢
  obtain ⟨prev, hg, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨_, ht, _⟩ := get_rel h id hg
  rw [ht]
  simp only [pure, Option.some.injEq] at hs
  subst ρ'
  exact ⟨_, rfl, map_env_rel h val id⟩
abbrev AddressRel (rs : List Region) (l : frameLayout)
    (f : Clight.Activation) (g : Cminor.Activation) : Prop :=
  ∀ id block, f.objects.find? (fun ob => ob.1 == id) = some (id, block) →
    ∃ r ∈ rs, r.source = block ∧ r.target = g.stackBlock ∧
      r.base = ((l.«field:Offsets».get? (encodeId id)).getD 0).toNat

end ClightToCminor

import internal.passes.clight2cminor.lean.Invariants

namespace ClightToCminor

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/clight2cminor»

def frameBytes (objects : List (Imp.Id × Nat)) : Nat := (objects.map Prod.snd).sum

/-- Prefix offset and size of the first matching source object. -/
def objectRange (id : Imp.Id) (base : Nat) : List (Imp.Id × Nat) → Option (Nat × Nat)
  | [] => none
  | (key, size) :: tail =>
    if id = key then some (base, size) else objectRange id (base + size) tail

private def place (objects : List (Imp.Id × Nat)) (initial : frameLayout) : frameLayout :=
  objects.foldl (fun l (id, bytes) =>
    placeObject ⟨encodeId id, UInt64.ofNat bytes⟩ l) initial

@[simp] private theorem place_cons (id size tail l) :
    place ((id, size) :: tail) l = place tail (placeObject ⟨encodeId id, UInt64.ofNat size⟩ l) := rfl

private theorem layout_eq (objects : List (Imp.Id × Nat)) :
    layout objects = place objects ⟨∅, 0⟩ := by
  simp [layout, «fold».list, place, List.foldl_map]

private theorem placeObject_size (l : frameLayout) (id : Imp.Id) (size : Nat)
    (bound : l.«field:Size».toNat + size < 2 ^ 64) :
    (placeObject ⟨encodeId id, UInt64.ofNat size⟩ l).«field:Size».toNat =
      l.«field:Size».toNat + size := by
  simp only [placeObject]
  have hs : size < 2 ^ 64 := by omega
  split <;> simp [UInt64.toNat_add, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt bound]

private theorem place_size (objects : List (Imp.Id × Nat)) (l : frameLayout)
    (bound : l.«field:Size».toNat + frameBytes objects < 2 ^ 64) :
    (place objects l).«field:Size».toNat = l.«field:Size».toNat + frameBytes objects := by
  induction objects generalizing l with
  | nil => simp [place, frameBytes]
  | cons ob tail ih =>
    obtain ⟨id, size⟩ := ob
    simp only [frameBytes, List.map_cons, List.sum_cons] at bound ⊢
    rw [place_cons, ih, placeObject_size]
    · unfold frameBytes
      omega
    · omega
    · rw [placeObject_size]
      · unfold frameBytes
        omega
      · omega

theorem layout_size (objects : List (Imp.Id × Nat)) (bound : frameBytes objects < 2 ^ 64) :
    (layout objects).«field:Size».toNat = frameBytes objects := by
  rw [layout_eq, place_size]
  · simp
  · simpa using bound

private theorem placeObject_get (l : frameLayout) (id key : Imp.Id) (size : Nat) :
    (placeObject ⟨encodeId key, UInt64.ofNat size⟩ l).«field:Offsets»[encodeId id]? =
      if id = key then (l.«field:Offsets»[encodeId id]?).or (some l.«field:Size»)
      else l.«field:Offsets»[encodeId id]? := by
  simp only [placeObject]
  split <;> rename_i h
  · rw [Std.TreeMap.contains_eq_isSome_getElem?] at h
    split <;> rename_i eq
    · subst key
      cases hget : l.«field:Offsets»[encodeId id]? <;> simp_all
    · rfl
  · rw [Std.TreeMap.contains_eq_isSome_getElem?] at h
    simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases eq : id = key
    · subst key
      cases hget : l.«field:Offsets»[encodeId id]? <;> simp_all
    · have hkey : encodeId key ≠ encodeId id := fun he => eq (encode_id_injective he.symm)
      simp [eq, hkey]

private theorem place_get (objects : List (Imp.Id × Nat)) (l : frameLayout) (id : Imp.Id)
    (bound : l.«field:Size».toNat + frameBytes objects < 2 ^ 64) :
    ((place objects l).«field:Offsets»[encodeId id]?).map UInt64.toNat =
      ((l.«field:Offsets»[encodeId id]?).map UInt64.toNat).or
        ((objectRange id l.«field:Size».toNat objects).map Prod.fst) := by
  induction objects generalizing l with
  | nil => simp [place, objectRange]
  | cons ob tail ih =>
    obtain ⟨key, size⟩ := ob
    simp only [frameBytes, List.map_cons, List.sum_cons] at bound
    have hs := placeObject_size l key size (by omega)
    rw [place_cons, ih, placeObject_get, hs]
    · by_cases eq : id = key
      · simp only [objectRange, eq, ↓reduceIte, Option.map_some]
        cases l.«field:Offsets»[encodeId key]? <;> rfl
      · simp [objectRange, eq]
    · rw [hs]
      unfold frameBytes
      omega

theorem layout_get (objects : List (Imp.Id × Nat)) (id : Imp.Id)
    (bound : frameBytes objects < 2 ^ 64) :
    ((layout objects).«field:Offsets»[encodeId id]?).map UInt64.toNat =
      (objectRange id 0 objects).map Prod.fst := by
  rw [layout_eq, place_get]
  · simp
  · simpa using bound

end ClightToCminor

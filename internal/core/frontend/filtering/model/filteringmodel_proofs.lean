import «internal».«core».«frontend».«filtering».«model».«filteringmodel»

namespace GoLean.«github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filtering/model».Proofs

theorem «missingObjectID» : Laws.«missingObjectID» := by
  intro c
  rfl

theorem «objectLookup» : Laws.«objectLookup» := by
  intro c id nonzero
  simp [lookupObject, nonzero]

end GoLean.«github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filtering/model».Proofs

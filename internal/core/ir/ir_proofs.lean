import internal.core.ir.ir

namespace GoLean.«github.com/frederik-jatzkowski/go-lean/internal/core/ir».Proofs

theorem «emptyValueKeepsType» : Laws.«emptyValueKeepsType» := by
  intro t
  rfl

theorem «countedFoldKeepsDirectStep» : Laws.«countedFoldKeepsDirectStep» := by
  intro count seed target
  rfl

theorem «listFoldUntilKeepsAbstractStep» : Laws.«listFoldUntilKeepsAbstractStep» := by
  intro items seed target
  rfl

end GoLean.«github.com/frederik-jatzkowski/go-lean/internal/core/ir».Proofs

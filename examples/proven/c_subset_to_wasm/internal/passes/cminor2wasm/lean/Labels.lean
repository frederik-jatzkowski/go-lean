import internal.passes.cminor2wasm.lean.Bridge

namespace CminorToWasm

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

/-- Cminor exits count only blocks. Wasm branches also count intervening loops and ifs. -/
inductive ExitTarget : List Bool → Nat → Nat → Prop where
  | here : ExitTarget (true :: labels) 0 0
  | throughBlock : ExitTarget labels depth index → ExitTarget (true :: labels) (depth + 1) (index + 1)
  | throughOther : ExitTarget labels depth index → ExitTarget (false :: labels) depth (index + 1)

theorem exitTarget_inBounds {labels depth index} (h : ExitTarget labels depth index) :
    depth ≤ index ∧ index < labels.length := by
  induction h <;> simp only [List.length_cons] at * <;> omega

private theorem scanExit {labels depth index} (h : ExitTarget labels depth index)
    (start : UInt64) (remaining : depth < 2 ^ 64) :
    («fold».listUntil «scanLabel» labels ⟨UInt64.ofNat depth, start⟩) =
      (⟨0, start + UInt64.ofNat index⟩, true) := by
  induction h generalizing start with
  | here =>
    simp [«fold».listUntil, «scanLabel»]
  | @throughOther labels depth index target ih =>
    simp [«fold».listUntil, «scanLabel», ih _ remaining, UInt64.ofNat_add, UInt64.add_assoc,
      UInt64.add_comm (1 : UInt64) (UInt64.ofNat index)]
  | @throughBlock labels depth index target ih =>
    have nonzero : UInt64.ofNat depth + 1 ≠ 0 := by
      change UInt64.ofNat depth + UInt64.ofNat 1 ≠ 0
      rw [← UInt64.ofNat_add]
      intro eq
      have values := congrArg UInt64.toNat eq
      simp [Nat.mod_eq_of_lt remaining] at values
    simp [«fold».listUntil, «scanLabel», nonzero, ih _ (by omega : depth < 2 ^ 64),
      UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm (1 : UInt64) (UInt64.ofNat index)]

/-- The generated scanner selects the Wasm label corresponding to the source exit. -/
theorem emitExit_correct {labels depth index} (h : ExitTarget labels depth index)
    (bounded : labels.length < 2 ^ 32) :
    decodeCode («emitExit» (UInt64.ofNat depth) labels) = [.br index] := by
  have within := exitTarget_inBounds h
  have dsmall : depth < 2 ^ 64 := by omega
  have ismall : index < 2 ^ 64 := by omega
  simp [«emitExit», scanExit h 0 dsmall, «instruction», decodeCode, decodeInstruction,
    Nat.mod_eq_of_lt ismall]

end CminorToWasm

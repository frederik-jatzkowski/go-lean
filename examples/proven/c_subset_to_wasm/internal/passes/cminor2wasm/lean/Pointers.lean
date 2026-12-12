import internal.passes.cminor2wasm.lean.Bridge

namespace CminorToWasm

/-- Adding a signed source displacement commutes with the modular target encoding. -/
theorem pointer_offset (base offset : Nat) (displacement : Core.Word)
    (h : 0 ≤ (offset : Int) + displacement.toInt) :
    BitVec.ofNat 64 (base + offset) + displacement =
      BitVec.ofNat 64 (base + ((offset : Int) + displacement.toInt).toNat) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  rw [BitVec.add_assoc]
  congr 1
  conv =>
    lhs
    rhs
    rw [← @BitVec.ofInt_toInt 64 displacement]
  change BitVec.ofInt 64 (Int.ofNat offset) + BitVec.ofInt 64 displacement.toInt =
    BitVec.ofInt 64 (Int.ofNat ((offset : Int) + displacement.toInt).toNat)
  rw [← BitVec.ofInt_add]
  exact congrArg (BitVec.ofInt 64) (Int.toNat_of_nonneg h).symm

/-- Every in-bounds dereference fits the target i32 address after wrapping. -/
theorem pointer_wrap (base offset : Nat) (h : base + offset < 2 ^ 32) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (base + offset)).toNat).toNat = base + offset := by
  have wide : base + offset < 2 ^ 64 := by omega
  simp [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt wide]

/-- Big source address constants use the same word modulo even before a dereference. -/
theorem pointer_constant (base offset : Nat) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 (UInt64.ofNat offset).toNat =
      BitVec.ofNat 64 (base + offset) := by
  rw [BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

end CminorToWasm

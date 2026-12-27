import internal.passes.cminor2wasm.lean.Bridge

namespace CminorToWasm

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

set_option maxRecDepth 3000 in
private theorem pageLoop (budget : UInt64) (fuel p : Nat) (index : UInt64)
    (room : p + fuel ≤ 65536) (enough : budget.toNat ≤ (p + fuel) * 65536) :
    let result := («fold».countUntil «pageStep» fuel index
      ⟨budget, UInt64.ofNat (p * 65536), UInt64.ofNat p⟩).1.«field:Pages».toNat
    p ≤ result ∧ result ≤ p + fuel ∧ budget.toNat ≤ result * 65536 := by
  induction fuel generalizing p index with
  | zero =>
    simp [«fold».countUntil, Nat.mod_eq_of_lt (show p < 2 ^ 64 by omega)] at enough ⊢
    exact enough
  | succ fuel ih =>
    have pSmall : p < 2 ^ 64 := by omega
    have capSmall : p * 65536 < 2 ^ 64 := by omega
    have pNat : (UInt64.ofNat p).toNat = p := by simp [Nat.mod_eq_of_lt pSmall]
    have capNat : (UInt64.ofNat (p * 65536)).toNat = p * 65536 := by
      simp [Nat.mod_eq_of_lt capSmall]
    simp only [«fold».countUntil, «pageStep», UInt64.le_iff_toNat_le, capNat]
    split
    · next enoughNow =>
      simp only [ite_true, pNat]
      exact ⟨Nat.le_refl p, Nat.le_add_right _ _, of_decide_eq_true enoughNow⟩
    · have capEq : p * 65536 + 65536 = (p + 1) * 65536 := by rw [Nat.add_mul, Nat.one_mul]
      have hCap : UInt64.ofNat (p * 65536) + 65536 =
          UInt64.ofNat ((p + 1) * 65536) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, capNat]
        change (p * 65536 + 65536) % (2 ^ 64) = ((p + 1) * 65536) % (2 ^ 64)
        rw [capEq]
      have hPage : UInt64.ofNat p + 1 = UInt64.ofNat (p + 1) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, pNat]
        rfl
      simp only [Bool.false_eq_true, ite_false]
      rw [hCap, hPage]
      have total : p + 1 + fuel = p + (fuel + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 fuel]
      have finish := ih (p + 1) (index + 1) (total ▸ room) (total ▸ enough)
      rw [total] at finish
      exact ⟨Nat.le_trans (Nat.le_succ p) finish.1, finish.2⟩

/-- The generated page count can be instantiated in Wasm and covers the configured budget. -/
theorem pages_cover (budget : UInt64) (h : budget.toNat ≤ 2 ^ 32) :
    («pages» budget).toNat ≤ 65536 ∧ budget.toNat ≤ («pages» budget).toNat * Wasm.pageSize := by
  have spec := pageLoop budget 65536 0 0 (by decide) (by omega)
  simpa [«pages», Wasm.pageSize] using spec

/-- Initial linear memory for the generated page count is zero-filled and large enough. -/
theorem pages_initialStore (p : Wasm.Program) (budget : UInt64) (h : budget.toNat ≤ 2 ^ 32)
    (memory : p.memory = some ⟨(«pages» budget).toNat, ByteArray.empty⟩) :
    ∃ bytes, Wasm.initialStore p = some ⟨p.globals, some bytes⟩ ∧
      budget.toNat ≤ bytes.size ∧ ∀ i, i < bytes.size → bytes[i]? = some 0 := by
  obtain ⟨valid, covers⟩ := pages_cover budget h
  let size := («pages» budget).toNat * Wasm.pageSize
  refine ⟨⟨Array.replicate size 0⟩, ?_, ?_, ?_⟩
  · have noOverflow : ¬65536 < («pages» budget).toNat := Nat.not_lt_of_ge valid
    simp [Wasm.initialStore, memory, noOverflow, size]
  · simpa [ByteArray.size, size] using covers
  · intro i inBounds
    simp only [getElem?_pos, inBounds]
    change some ((Array.replicate size (0 : UInt8))[i]'(inBounds)) = some 0
    simp

end CminorToWasm

import internal.passes.clight2cminor.lean.Regions

namespace ClightToCminor

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/clight2cminor» (frameLayout)

private theorem loadBytes_rel {rs : List Region} {m n : Mem} (h : MemoryRel rs m n)
    {r : Region} (member : r ∈ rs) (count offset : Nat) {bits : Nat}
    (read : loadBytes (m.load r.source) offset count = some bits) :
    loadBytes (n.load r.target) (r.base + offset) count = some bits := by
  induction count generalizing offset bits with
  | zero => exact read
  | succ k ih =>
    simp only [loadBytes] at read ⊢
    obtain ⟨byte, hb, rem⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨len, hlen, hi⟩ := (Mem.exists_load_iff ..).mp ⟨byte, hb⟩
    have eq : len = r.size := Option.some.inj (hlen.symm.trans (h.sourceSize r member))
    subst len
    obtain ⟨high, hh, hv⟩ := Option.bind_eq_some_iff.mp rem
    rw [← h.read r member offset hi, hb]
    change (loadBytes (n.load r.target) (r.base + offset + 1) k).bind _ = some bits
    rw [Nat.add_assoc, ih _ hh]
    exact hv

private theorem loadWord_rel {rs : List Region} {m n : Mem} (h : MemoryRel rs m n)
    {v w result : Value} (hv : ValueRel rs v w) (read : loadWord m v = some result) :
    ∃ word, loadWord n w = some (.Vint word) ∧ ValueRel rs result (.Vint word) := by
  cases hv with
  | int _ => simp [loadWord] at read
  | undef => simp [loadWord] at read
  | ptr member i =>
    simp only [loadWord] at read ⊢
    obtain ⟨bits, hb, hv⟩ := Option.bind_eq_some_iff.mp read
    rw [loadBytes_rel h member 8 i hb]
    have eq : Value.Vint (BitVec.ofNat 64 bits) = result := Option.some.inj hv
    subst result
    exact ⟨_, rfl, .int _⟩

private theorem offset_shift (base offset : Nat) (displacement : Int)
    (ok : ¬ (offset : Int) + displacement < 0) :
    ¬ ((base + offset : Nat) : Int) + displacement < 0 ∧
      (((base + offset : Nat) : Int) + displacement).toNat =
        base + ((offset : Int) + displacement).toNat := by
  omega

theorem eval_rel {rs : List Region} {m n : Mem} {f : Clight.Activation} {g : Cminor.Activation}
    {l : frameLayout} (mem : MemoryRel rs m n) (env : EnvRel rs f.env g.env)
    (addresses : AddressRel rs l f g) (e : Clight.Expr) {v : Value}
    (he : Clight.eval m f e = some v) :
    ∃ w, Cminor.eval n g (compiledExpr l e) = some w ∧ ValueRel rs v w := by
  induction e generalizing v with
  | int word =>
    simp [Clight.eval, Imp.eval] at he
    subst v
    exact ⟨_, by simp [Cminor.eval, Imp.eval], .int _⟩
  | var id =>
    simp only [Clight.eval, Imp.eval] at he
    obtain ⟨val, hb, hv⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨w, hw, hr⟩ := get_rel env id hb
    cases hr with
    | undef => simp at hv
    | int word =>
      cases hv
      exact ⟨_, by simp [Cminor.eval, Imp.eval, hw], .int word⟩
    | ptr member i =>
      cases hv
      exact ⟨_, by simp [Cminor.eval, Imp.eval, hw], .ptr member i⟩
  | addr id =>
    simp only [Clight.eval, Imp.eval] at he
    obtain ⟨⟨key, block⟩, hf, hv⟩ := Option.map_eq_some_iff.mp he
    have eq : key = id := by
      have := List.find?_some hf
      simpa using this
    subst key
    subst v
    obtain ⟨r, hr, hsrc, htgt, hbase⟩ := addresses id block hf
    refine ⟨.Vptr r.target (r.base + 0), ?_,
      by simpa [hsrc] using ValueRel.ptr hr 0⟩
    rw [compiledExpr_addr, Cminor.eval, Imp.eval, htgt, Nat.add_zero, hbase]

  | offset a d ia id =>
    simp only [Clight.eval, Imp.eval] at he
    obtain ⟨va, ha, hr⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨wa, hwa, hpa⟩ := ia ha
    cases hpa with
    | int _ => simp at hr
    | undef => simp at hr
    | ptr member offset =>
      simp only at hr
      obtain ⟨vd, hd, rest⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨wd, hwd, hpd⟩ := id hd
      cases hpd with
      | undef => simp at rest
      | ptr _ _ => simp at rest
      | int word =>
        rename_i r
        change (if (offset : Int) + word.toInt < 0 then none else
          some (.Vptr r.source ((offset : Int) + word.toInt).toNat)) = some v at rest
        by_cases test : (offset : Int) + word.toInt < 0
        · simp [test] at rest
        · rw [ite_eq_right test] at rest
          have hv := Option.some.inj rest
          subst v
          obtain ⟨ok, eq⟩ := offset_shift r.base offset word.toInt test
          refine ⟨_, ?_, .ptr member _⟩
          unfold Cminor.eval at hwa hwd
          simp [Cminor.eval, Imp.eval, hwa, hwd]
          exact ⟨by omega, by simpa using eq⟩
  | load a ia =>
    simp only [Clight.eval, Imp.eval] at he
    obtain ⟨va, ha, hr⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨wa, hwa, hpa⟩ := ia ha
    obtain ⟨word, read, value⟩ := loadWord_rel mem hpa hr
    unfold Cminor.eval at hwa
    exact ⟨_, by simp [Cminor.eval, Imp.eval, hwa, read], value⟩
  | bin op a b ia ib =>
    simp only [Clight.eval, Imp.eval] at he
    obtain ⟨va, ha, hrest⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨wa, hwa, hpa⟩ := ia ha
    cases hpa with
    | undef => simp at hrest
    | ptr _ _ => simp at hrest
    | int x =>
      obtain ⟨vb, hb, hresult⟩ := Option.bind_eq_some_iff.mp hrest
      obtain ⟨wb, hwb, hpb⟩ := ib hb
      cases hpb with
      | undef => simp at hresult
      | ptr _ _ => simp at hresult
      | int y =>
        obtain ⟨bits, hop, hv⟩ := Option.bind_eq_some_iff.mp hresult
        cases hv
        simp only [Cminor.eval] at hwa hwb
        exact ⟨_, by simp [Cminor.eval, Imp.eval, hwa, hwb, hop], .int bits⟩

end ClightToCminor

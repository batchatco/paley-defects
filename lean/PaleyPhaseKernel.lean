import PaleyPhaseDistance

/-! The subgroup of a nontrivial complex character and its cosets. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]
variable {χ : MulChar (ZMod p) ℂ}

theorem phase_power (hk : 1 ≤ k) (hχ : χ^k = 1) {x : ZMod p} (hx : x ≠ 0) :
    χ x ^ k = 1 ∧ ‖χ x‖ = 1 := by
  have hh : χ x ^ k = 1 := by
    rw [← χ.pow_apply' (by omega : k ≠ 0),hχ]
    exact MulChar.one_apply_coe (Units.mk0 x hx)
  refine ⟨hh,(pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : k ≠ 0)).mp ?_⟩
  rw [← norm_pow,hh,norm_one]

theorem phase_kernel (hk : 1 ≤ k) (hχ : χ^k = 1) (hne : χ ≠ 1) :
    let t := Nat.card χ.toUnitHom.ker
    2*t ≤ p ∧ p ≤ 2*k*t := by
  let f := χ.toUnitHom
  have : NeZero k := ⟨by omega⟩
  have hm : f.range ≤ rootsOfUnity k ℂ := by
    rintro _ ⟨x,rfl⟩
    rw [mem_rootsOfUnity,Units.ext_iff,Units.val_pow_eq_pow_val,Units.val_one]
    exact (phase_power hk hχ x.ne_zero).1
  have ht : f.ker.index ≤ k := by
    rw [Subgroup.index_ker]
    exact (Subgroup.card_le_of_le hm).trans (card_rootsOfUnity _ _)
  have ha : f.ker.index ≠ 1 := by
    intro hi
    have hh := MonoidHom.ker_eq_top_iff.mp (Subgroup.index_eq_one.mp hi)
    apply hne
    apply MulChar.ext
    intro a
    rw [MulChar.one_apply_coe]
    exact congrArg Units.val (DFunLike.congr_fun hh a)
  have hc := f.ker.index_mul_card
  rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ),ZMod.card_units] at hc
  have hp := (Fact.out : p.Prime).one_lt
  have hf : 2 ≤ f.ker.index := by
    by_contra! h
    rw [show f.ker.index = 0 by omega,zero_mul] at hc
    omega
  change 2*Nat.card f.ker ≤ p ∧ p ≤ 2*k*Nat.card f.ker
  rw [mul_assoc]
  have := Nat.mul_le_mul_right (Nat.card f.ker) hf
  have := Nat.mul_le_mul_right (Nat.card f.ker) ht
  omega

theorem phase_coset (χ : MulChar (ZMod p) ℂ) (u : (ZMod p)ˣ)
    {x : ZMod p} (hx : x ≠ 0) :
    (∃ h : χ.toUnitHom.ker, x = ↑(u*h.val)) ↔ χ x = χ u := by
  let f := χ.toUnitHom
  let v := Units.mk0 x hx
  change (∃ h : f.ker, x = ↑(u*h.val)) ↔ (f v).val = (f u).val
  constructor
  · rintro ⟨h,hh⟩
    have he : v = u*h.val := Units.ext hh
    rw [he,map_mul,MonoidHom.mem_ker.mp h.property,mul_one]
  · intro hh
    have h : u⁻¹*v ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,Units.ext hh,inv_mul_cancel]
    exact ⟨⟨_,h⟩,by simp [v]⟩

end
end Paley.Raise

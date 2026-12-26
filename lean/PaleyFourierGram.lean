import PaleyFourier
open Finset Matrix ZMod
open scoped ComplexConjugate
namespace Paley.Frame
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Real

theorem north (j : Index p) : ((fourier p false)ᴴ * fourier p false) none j =
    gram p ℂ none j := by
  let z : ↥(residues p) := ⟨0,by simp [residues]⟩
  rw [Matrix.mul_apply,sum_eq_single z]
  · cases j <;> simp [z,fourier,weightDFT,gram,conference,entry]
  · intro x _ h
    have hx : x.val ≠ 0 := fun he => h (Subtype.ext he)
    simp [fourier,hx]
  · simp

theorem fourier_gram (hp : p % 4 = 1) :
    (fourier p false)ᴴ * fourier p false = gram p ℂ := by
  ext i j
  cases i with
  | none => exact north j
  | some i =>
    cases j with
    | none =>
      let z : ↥(residues p) := ⟨0,by simp [residues]⟩
      rw [Matrix.mul_apply,sum_eq_single z]
      · simp [z,fourier,weightDFT,gram,conference,entry]
      · intro x _ h
        have hx : x.val ≠ 0 := fun he => h (Subtype.ext he)
        simp [fourier,hx]
      · simp
    | some j =>
      rw [finite_gram hp]
      have hp' := (Fact.out : p.Prime).pos
      have hs : (↑(√p):ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt
        (sqrt_pos_of_pos (by positivity : (0:ℝ)<p)))
      have ht : (↑(√p):ℂ)^2 = p := by norm_cast;exact sq_sqrt (by positivity)
      simp only [Bool.false_eq_true,ite_false,add_zero,gram,Matrix.add_apply,Matrix.one_apply,
        Option.some.injEq,Matrix.smul_apply,smul_eq_mul,conference,of_apply,entry,leg]
      change _ = (if i = j then 1 else 0) + (↑(√p):ℂ)⁻¹ * leg (i-j)
      unfold leg; split <;> rw [← ht] <;> field_simp; ring

theorem finite_difference (hp : p % 4 = 1) (i j : ZMod p) :
    ‖((fourier p true)ᴴ * fourier p true) (some i) (some j) -
      ((fourier p false)ᴴ * fourier p false) (some i) (some j)‖ ≤ 2/(p:ℝ) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpc : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hn : (p:ℂ)+1 ≠ 0 := by exact_mod_cast (show p+1 ≠ 0 by omega)
  rw [finite_gram hp,finite_gram hp]
  simp only [ite_true,Bool.false_eq_true,ite_false,add_zero]
  by_cases he : i = j
  · subst j
    simp only [ite_true,sub_self,leg,MulChar.map_zero,Int.cast_zero,zero_mul,add_zero,
      div_self hn,div_self hpc,norm_zero]
    positivity
  rw [ite_eq_right he,zero_add]
  let x := leg (i-j)*(↑(√p):ℂ)
  have hx : ‖x‖ = √p := by
    unfold x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    have h : ‖leg (i-j)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 2 ≠ 0)).mp
        (by rw [← norm_pow,leg_sq (sub_ne_zero.mpr he),norm_one])
    rw [h,one_mul]
  change ‖(x+1)/((p:ℂ)+1)-x/p‖ ≤ _
  rw [show (x+1)/((p:ℂ)+1)-x/p = ((p:ℂ)-x)/((p:ℂ)*(p+1)) by field_simp;ring,
    norm_div,norm_mul,Complex.norm_natCast,
    show ‖(p:ℂ)+1‖ = (p:ℝ)+1 by norm_cast]
  rw [div_le_div_iff₀ (by positivity) hp']
  have hb := norm_sub_le (p:ℂ) x
  rw [Complex.norm_natCast,hx] at hb
  nlinarith [sqrt_nonneg (p:ℝ),sq_sqrt hp'.le, mul_le_mul_of_nonneg_right
    (show ‖(p:ℂ)-x‖ ≤ 2*((p:ℝ)+1) by nlinarith [sq_sqrt hp'.le]) hp'.le]

end
end Paley.Frame

import PaleySharpCharge

/-! The weighted arithmetic-geometric mean step in exponential form. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}

open Real

theorem exp_tangent (a b : ℝ) : (1+(a-b))*exp b ≤ exp a := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (a-b)) (exp_pos b).le
  rwa [mul_comm (exp _) (exp _),← exp_add,add_sub_cancel,add_comm (a-b)] at h

theorem mean_boost {x y u₀ : ℝ} (hl : 1 ≤ l) (ht : 0 ≤ u₀)
    (hxy : x ≤ (1+u₀)*y) :
    exp (-y/l)*(1+u₀) ≤ exp (-x/l)+u₀ := by
  have hh : (0:ℝ) < l := by positivity
  have hh' : (1+u₀) ≤ 1+(-x/l- -y/l)+u₀*(1+(0- -y/l)) := by
    field_simp
    linarith only [hxy]
  have h := exp_tangent 0 (-y/l)
  rw [exp_zero] at h
  linarith only [exp_tangent (-x/l) (-y/l),mul_le_mul_of_nonneg_left h ht,
    mul_le_mul_of_nonneg_right hh' (exp_pos (-y/l)).le]

theorem exp_root (x : ℝ) (hl : 1 ≤ l) :
    exp (-x/l)^l = exp (-x) := by
  rw [← exp_nat_mul,mul_div_cancel₀ _ (by positivity)]

theorem mean_power {x y t' b u₀ : ℝ} (hl : 1 ≤ l) (ht : 0 ≤ t')
    (hx : 0 ≤ u₀) (hxy : x ≤ (1+u₀)*y) (hb : t'*u₀^l ≤ b) :
    exp (-y)*t'*(1+u₀)^l ≤
      ((exp (-x)*t')^((l:ℝ)⁻¹) + b^((l:ℝ)⁻¹))^l := by
  let u := t'^((l:ℝ)⁻¹)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u^l = t' := rpow_inv_natCast_pow ht (by omega)
  have h0 : 0 ≤ b := le_trans (by positivity) hb
  have h1 : exp (-x/l)*u ≤ (exp (-x)*t')^((l:ℝ)⁻¹) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : l ≠ 0)).mp
    rw [mul_pow,exp_root x hl,hu',rpow_inv_natCast_pow (by positivity) (by omega)]
  have h2 : u₀*u ≤ b^((l:ℝ)⁻¹) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : l ≠ 0)).mp
    rwa [mul_pow,hu',rpow_inv_natCast_pow h0 (by omega),mul_comm]
  have h3 := mul_le_mul_of_nonneg_right (mean_boost hl hx hxy) hu
  rw [add_mul] at h3
  have h4 := pow_le_pow_left₀ (by positivity) (h3.trans (add_le_add h1 h2)) l
  rw [mul_pow,mul_pow,exp_root y hl,hu',mul_right_comm] at h4
  exact h4

end
end Paley.Raise

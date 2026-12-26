import PaleyFixedCharge

/-! A loss of 32768 at descent can be recovered by a box of relative
height at least 1/H. Work with the actual ratio after rounding. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}

theorem boost_scalar {u x : ℝ} (hu : 1 ≤ u) (hx : 0 ≤ x) (hh : 1 ≤ H*x) :
    u*(1+x) ≤ 1 + u^(H+1)*x := by
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ u-1 by linarith) (H+1)
  rw [show 1+(u-1) = u by ring,Nat.cast_add,Nat.cast_one] at hb
  linarith only [mul_le_mul_of_nonneg_right hb hx,
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hu)]

theorem root_gain {x a b : ℝ} (hl : 1 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hh : 1 ≤ H*x)
    (hm : a*131072^(H+1)*x^l ≤ b) :
    a*131072*(1+x)^l ≤ (a ^ (l : ℝ)⁻¹ + b ^ (l : ℝ)⁻¹)^l := by
  let u := (131072 : ℝ) ^ (l : ℝ)⁻¹
  let v := a ^ (l : ℝ)⁻¹
  have hu : 1 ≤ u := Real.one_le_rpow (by norm_num) (by positivity)
  have hv : 0 ≤ v := by unfold v; positivity
  have h0 := show l ≠ 0 by omega
  have hu' : u^l = 131072 := Real.rpow_inv_natCast_pow (by norm_num) h0
  have hv' : v^l = a := Real.rpow_inv_natCast_pow ha h0
  have hu0 : 0 ≤ u := by linarith
  have hc : v * u^(H+1) * x ≤ b ^ (l : ℝ)⁻¹ := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) h0).mp
    rw [Real.rpow_inv_natCast_pow hb h0,mul_pow,mul_pow,hv',← pow_mul,
      mul_comm (H+1),pow_mul,hu']
    exact hm
  have hd : v*u*(1+x) ≤ v + b ^ (l : ℝ)⁻¹ := by
    linarith only [mul_le_mul_of_nonneg_left (boost_scalar hu hx hh) hv,hc]
  have h := pow_le_pow_left₀ (by positivity) hd l
  rw [mul_pow,mul_pow,hv',hu'] at h
  exact h


def loss (H : ℕ) := 4 * 131072^H

theorem loss_pos (H : ℕ) : 0 < loss H := by unfold loss; positivity

theorem gain_power {x v b : ℝ} (hl : 1 ≤ l) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hh : 1 ≤ H*x) (hm : v*x^l ≤ b) :
    4*v*(1+x)^l / (loss H : ℝ) ≤
      ((v / (32768*(loss H : ℝ))) ^ (l : ℝ)⁻¹ + b ^ (l : ℝ)⁻¹)^l := by
  have hd := loss_pos H
  have he : (131072 : ℝ)^(H+1) = 32768*↑(loss H) := by
    unfold loss
    push_cast
    rw [pow_succ]
    ring
  have ha : v / (32768*(loss H : ℝ))*131072^(H+1)*x^l ≤ b := by
    rw [he,div_mul_cancel₀ _ (by positivity)]
    exact hm
  refine le_trans (le_of_eq ?_) (root_gain hl (by positivity) hb hx hh ha)
  ring

theorem adaptive_gain (hl : 1 ≤ l) (he : 0 < E) (hh : h ≤ E) (hh' : E ≤ H*h)
    (hj : j+j+(l-1)*h ≤ 4*j) :
    (↑(j+j+(l-1)*h : ℕ) : ℝ)*(↑(E+h : ℕ) : ℝ)^(l-1)/↑(loss H) ≤
      boosted l j h ((E : ℝ)^(l-1)/(32768*↑(loss H))*j) := by
  let x := (h : ℝ) / E
  have h0 : 0 ≤ x := by unfold x; positivity
  have h1 : x ≤ 1 := (div_le_one (by positivity : (0:ℝ) < E)).mpr (by exact_mod_cast hh)
  have h2 : 1 ≤ (H:ℝ)*x := by
    unfold x
    rw [← mul_div_assoc]
    exact (one_le_div (by positivity : (0:ℝ) < E)).mpr (by exact_mod_cast hh')
  have hx : (E : ℝ)*x = h := mul_div_cancel₀ _ (by positivity)
  have hm : (j:ℝ)*E^(l-1)*x^l ≤ j*(h:ℝ)^(l-1) := by
    rw [← hx,mul_pow,← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show x^l = x^(l-1)*x by rw [← pow_succ,show l-1+1 = l by omega]]
    exact mul_le_of_le_one_right (by positivity) h1
  have hg := gain_power hl (by positivity) (by positivity) h0 h2 hm
  unfold boosted
  rw [show (E:ℝ)^(l-1)/(32768*↑(loss H))*j =
    (j:ℝ)*E^(l-1)/(32768*↑(loss H)) by ring]
  apply le_trans _ hg
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.cast_add E h,show (E:ℝ)+h = E*(1+x) by rw [mul_add,mul_one,hx],mul_pow,
    ← mul_assoc,← mul_assoc (4:ℝ)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
  · exact pow_le_pow_right₀ (by linarith) (Nat.sub_le l 1)

end
end Paley.Raise

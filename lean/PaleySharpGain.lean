import PaleySharpMean

/-! Recovery of the moving threshold after enlargement. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}

open Real

def fracAt (z : ℝ) := exp (-(z/2))

theorem sharp_mean_input {x : ℝ} (hd : 0 < δ) (ht : log 4+60*δ ≤ τ)
    (hv : z-v ≤ δ) (hx : 0 ≤ x) (hu : x ≤ 1) (hl : 2*τ-δ ≤ x*z) :
    z/2 + log (stepLoss δ) ≤ (1+x)*(v/2-δ) := by
  have hg : log (stepLoss δ) ≤ log 4 + 50*δ := by
    unfold stepLoss
    rw [log_mul (by norm_num) (by positivity)]
    linarith only [log_le_sub_one_of_pos (show 0 < 1+50*δ by positivity)]
  linarith only [hg,ht,hv,hl,mul_le_mul_of_nonneg_left hv hx,
    mul_le_mul_of_nonneg_left hu hd.le,hd]

theorem sharp_gain {r : ℕ} {x : ℝ} (hl : 1 ≤ l) (he : 0 < E) (hd : 0 < δ)
    (hx : 0 ≤ x) (hh : (E:ℝ)*x = h) (hr : (j:ℝ)*x ≤ r)
    (hg : (↑(j+r+(l-1)*h:ℕ):ℝ) ≤ (1+x+δ)*j)
    (hi : z/2 + log (stepLoss δ) ≤ (1+x)*(v/2-δ)) :
    fracAt v * (↑(j+r+(l-1)*h:ℕ):ℝ) * (↑(E+h:ℕ):ℝ)^(l-1) ≤
      boosted l r h (fracAt z / stepLoss δ * (E:ℝ)^(l-1)*j) := by
  have hm : (j:ℝ)*E^(l-1)*x^l ≤ r*(h:ℝ)^(l-1) := by
    rw [← hh,mul_pow,show x^l = x^(l-1)*x by rw [← pow_succ,show l-1+1 = l by omega]]
    linarith only [mul_le_mul_of_nonneg_right hr
      (show 0 ≤ (E:ℝ)^(l-1)*x^(l-1) by positivity)]
  have hb := mean_power hl (by positivity) hx hi hm
  have hs : 0 < stepLoss δ := by unfold stepLoss; positivity
  rw [show exp (-(z/2+log (stepLoss δ))) = fracAt z/stepLoss δ by
    rw [neg_add,exp_add,exp_neg (log _),exp_log hs,div_eq_mul_inv]; rfl,
    show exp (-(v/2-δ)) = fracAt v*exp δ by
      rw [neg_sub,sub_eq_add_neg,exp_add,mul_comm]; rfl] at hb
  unfold boosted
  rw [show fracAt z/stepLoss δ * (E:ℝ)^(l-1)*j =
     fracAt z/stepLoss δ * (j* (E:ℝ)^(l-1)) by ring]
  refine le_trans ?_ hb
  have ha : (↑(j+r+(l-1)*h:ℕ):ℝ) ≤ exp δ*(1+x)*j := by
    apply hg.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp δ)
      (show 0 ≤ 1+x by positivity),mul_nonneg hd.le hx]
  rw [Nat.cast_add E h,show (E:ℝ)+h = E*(1+x) by rw [mul_add,mul_one,hh],mul_pow,
    show (1+x)^l = (1+x)^(l-1)*(1+x) by rw [← pow_succ,show l-1+1 = l by omega]]
  have hp : 0 < fracAt v := exp_pos _
  linarith only [mul_le_mul_of_nonneg_right ha
    (show 0 ≤ fracAt v*(E:ℝ)^(l-1)*(1+x)^(l-1) by positivity)]

end
end Paley.Raise

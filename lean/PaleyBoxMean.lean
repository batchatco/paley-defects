import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Paley.Box
open Finset
noncomputable section

def root (d : ℕ) (x : ℝ) := x ^ (d : ℝ)⁻¹

theorem combine {x c v w : ℝ} (d : ℕ) (hx : 0 < x) (hc : 0 < c)
    (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (v+w)^(d+1) ≤ (v^(d+1)/x^d + w^(d+1)/c^d)*(x+c)^d := by
  have hp := add_pos hx hc
  have h := (convexOn_pow (𝕜 := ℝ) (d+1)).2
    (Set.mem_Ici.mpr (div_nonneg hv hx.le)) (Set.mem_Ici.mpr (div_nonneg hw hc.le))
    (div_nonneg hx.le hp.le) (div_nonneg hc.le hp.le)
    (by rw [← add_div, div_self hp.ne'])
  simp only [smul_eq_mul] at h
  rw [show x/(x+c)*(v/x)+c/(x+c)*(w/c) = (v+w)/(x+c) by field_simp,
      div_pow, div_pow, div_pow] at h
  refine ((div_le_iff₀ (by positivity : 0 < (x+c)^(d+1))).mp h).trans_eq ?_
  rw [pow_succ x, pow_succ c, pow_succ (x+c)]
  field_simp

theorem fraction {d : ℕ} {z m c : ℝ} (hd : d ≠ 0) (hz : 0 ≤ z)
    (hzm : z ≤ m) (hm : 0 < m) (hc : 0 < c) :
    z/m * (root d m+c)^d ≤ (root d z+c)^d := by
  have hx : 0 < root d m := Real.rpow_pos_of_pos hm _
  have hy : 0 ≤ root d z := Real.rpow_nonneg hz _
  have hle : root d z ≤ root d m := Real.rpow_le_rpow hz hzm (by positivity)
  have h : root d z / root d m * (root d m+c) ≤ root d z+c := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hx]
    nlinarith
  have h' := pow_le_pow_left₀ (by positivity) h d
  rw [mul_pow,div_pow] at h'
  simpa only [root,Real.rpow_inv_natCast_pow hz hd, Real.rpow_inv_natCast_pow hm.le hd] using h'

theorem mean {d : ℕ} {m N b r : ℝ} (hd : d ≠ 0) (hm : 0 < m)
    (hN : 0 ≤ N) (hb : 0 < b) (hr : 0 ≤ r) :
    (root (d+1) N + root (d+1) (r*b))^(d+1) ≤
    (N/m+r) * (root d m + root d b)^d := by
  have h := combine d (Real.rpow_pos_of_pos hm (d : ℝ)⁻¹)
    (Real.rpow_pos_of_pos hb (d : ℝ)⁻¹)
    (Real.rpow_nonneg hN ((↑(d+1 : ℕ) : ℝ)⁻¹))
    (Real.rpow_nonneg (mul_nonneg hr hb.le) ((↑(d+1 : ℕ) : ℝ)⁻¹))
  rw [Real.rpow_inv_natCast_pow hN (Nat.succ_ne_zero d),
      Real.rpow_inv_natCast_pow (mul_nonneg hr hb.le) (Nat.succ_ne_zero d),
      Real.rpow_inv_natCast_pow hm.le hd, Real.rpow_inv_natCast_pow hb.le hd,
      mul_div_cancel_right₀ _ hb.ne'] at h
  exact h
end
end Paley.Box

import PaleySharpRates

/-! Polynomial prefactors are absorbed by the strict slack in the rates. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}
open Real
variable {i I : ℕ}
open Filter
variable {b c C U Y : ℝ}

theorem expense_limit (hz : 0 < z) (hi : (i:ℝ)+1 ≤ (b^2+2)*Y^2)
    (hu : z ≤ b*Y+1)
    (hh : 384*(b^2+2)^4*exp 1*Y^8 ≤ exp ((C-b)*Y)) :
    (sharpExpense i z : ℝ) ≤ exp (C*Y) := by
  have he : 1 ≤ exp z := one_le_exp hz.le
  have hl : (labelFactor i z : ℝ) ≤ 3*((i:ℝ)+1)*exp z := by
    unfold labelFactor
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2*((i:ℝ)+1)*exp z by positivity),
      he,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (exp_pos z).le]
  have h1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hi 4)
    (exp_le_exp.mpr hu) (exp_pos z).le (by positivity)
  rw [exp_add] at h1
  have h2 := mul_le_mul_of_nonneg_right hh (exp_pos (b*Y)).le
  rw [← exp_add,show (C-b)*Y+b*Y = C*Y by ring] at h2
  unfold sharpExpense
  push_cast
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hl (show 0 ≤ ((i:ℝ)+1)^3 by positivity)]

theorem potential_limit (hg : 0 < g) (hb : U < g*b^3)
    (hy : 1 ≤ Y) (hz : b*Y ≤ z) (hb' : 0 < b)
    (hi : (i:ℝ)+1 ≤ (b^2+2)*Y^2)
    (hh : 27*(b^2+2)*exp (g*v^3)*Y^2 ≤ exp ((g*b^3-U)*Y)) :
    27*((i:ℝ)+1)*exp (U*Y^3) ≤ potential g z v := by
  have h1 : (g*b^3-U)*Y ≤ (g*b^3-U)*Y^3 :=
    mul_le_mul_of_nonneg_left (by simpa using
      (pow_le_pow_right₀ hy (by decide : 1 ≤ (3:ℕ)))) (by linarith)
  have h2 := mul_le_mul_of_nonneg_right (hh.trans (exp_le_exp.mpr h1))
    (exp_pos (U*Y^3-g*v^3)).le
  rw [← exp_add,show (g*b^3-U)*Y^3+(U*Y^3-g*v^3) = g*((b*Y)^3-v^3) by ring,
    exp_sub] at h2
  have h4 : 27*(b^2+2)*Y^2*exp (U*Y^3) ≤ exp (g*((b*Y)^3-v^3)) := by
    refine le_trans (le_of_eq ?_) h2
    field_simp
  unfold potential
  apply le_trans _ (show exp (g*((b*Y)^3-v^3)) ≤ exp (g*(z^3-v^3)) by
    apply exp_le_exp.mpr
    have := pow_le_pow_left₀ (by positivity) hz 3
    exact mul_le_mul_of_nonneg_left (by linarith) hg.le)
  linarith only [h4,mul_le_mul_of_nonneg_right hi (exp_pos (U*Y^3)).le]

end
end Paley.Raise

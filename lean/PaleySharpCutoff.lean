import PaleySharpBox

/-! Contraction of the cutoff along the cubic potential. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}
open Real
variable {i I : ℕ}

theorem contract_field {J' : ℕ} (b : SharpRoom n k E R K δ θ)
    (f : Rounding n k E R (K*R) L N A δ w) (hj : j ≤ 4*N) (ht : n < j)
    (hr : J' ≤ 4*j) (hh : h ≤ E) : J'+h+h ≤ R := by
  have hj' : (j:ℝ) ≤ 4*N := by exact_mod_cast hj
  have h1 : (6:ℝ)*j ≤ R := by
    linarith only [hj',f.bounds.2.2.1,f.narrow,f.wpos,
      mul_le_mul_of_nonneg_right b.small (Nat.cast_nonneg R)]
  have h2 : 6*j ≤ R := by exact_mod_cast h1
  have h3 : (E:ℝ) ≤ n := by
    linarith only [b.basic.2.2.2,mul_le_mul_of_nonneg_right b.small (Nat.cast_nonneg n),
      Nat.cast_nonneg (α := ℝ) n]
  have h4 : E ≤ n := by exact_mod_cast h3
  omega

theorem contract_power {J' : ℕ} {v₀ : ℝ}
    (f : Rounding n k E R (scaleK a z*R) L N A δ w)
    (ha : 0 < a) (hz : 0 ≤ z) (hg : 0 < g)
    (hs : log 40 ≤ (1-a-6*τ*g)*z) (hc : z^3-v^3 ≤ 6*τ*z)
    (hn : (E:ℝ)*exp z ≤ n) (hR : (R:ℝ) ≤ n*potential g z v₀)
    (hj : j ≤ 4*N) (hr : J' ≤ 4*j) :
    (J':ℝ) ≤ n*potential g v v₀ := by
  have h1 : (J':ℝ) ≤ 4*j := by exact_mod_cast hr
  have hj' : (j:ℝ) ≤ 4*N := by exact_mod_cast hj
  have h2 : (J':ℝ) ≤ 20*w := by linarith only [h1,hj',f.bounds.2.2.1]
  have hh : (J':ℝ)*exp z ≤ 40*exp (a*z)*R := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast f.npos)
    have hm := f.mass
    rw [Nat.cast_mul] at hm
    have ht := mul_le_mul hn (scaleK_bounds ha hz).2.2 (Nat.cast_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg R),
      congrArg (fun x : ℝ => 20*x*exp z) hm,
      mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ n*exp z by positivity)]
  have hh' : 40*exp (a*z)*potential g z v₀ ≤ potential g v v₀*exp z := by
    unfold potential
    rw [← exp_log (by norm_num : (0:ℝ) < 40),← exp_add,← exp_add,← exp_add,exp_le_exp]
    linarith only [hs,mul_le_mul_of_nonneg_left hc hg.le]
  apply le_of_mul_le_mul_right _ (exp_pos z)
  linarith only [hh,mul_le_mul_of_nonneg_left hR (show 0 ≤ 40*exp (a*z) by positivity),
    mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg n)]

end
end Paley.Raise

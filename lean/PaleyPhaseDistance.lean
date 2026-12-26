import PaleyUnequalResult
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! An elementary gap between distinct roots of unity. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}

theorem root_distance {z : ℂ} (hk : 1 ≤ k) (hn : ‖z‖ = 1)
    (hp : z^k = 1) (hz : z ≠ 1) : 1 ≤ (k:ℝ)*‖z-1‖ := by
  have hs : ∑ i ∈ range k, z^i = 0 := by
    apply (mul_eq_zero.mp ((geom_sum_mul z k).trans (sub_eq_zero.mpr hp))).resolve_right
    exact sub_ne_zero.mpr hz
  have hb (i : ℕ) (hi : i ∈ range k) : ‖z^i-1‖ ≤ (k:ℝ)*‖z-1‖ := by
    rw [← geom_sum_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    simp only [norm_pow,hn,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (mem_range.mp hi).le
  have h := norm_sum_le_of_le (range k) hb
  rw [sum_sub_distrib,hs,zero_sub,norm_neg,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,Complex.norm_natCast] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
  simpa only [mul_one] using h

theorem phase_pair {z w : ℂ} (hk : 1 ≤ k) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hz' : z^k = 1) (hw' : w^k = 1) (hne : z ≠ w) :
    1 ≤ 4*(k:ℝ)^2*(2-‖z+w‖) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have ht := root_distance (z := z/w) hk (by rw [norm_div,hz,hw,div_one])
    (by rw [div_pow,hz',hw',div_one]) (by rwa [ne_eq,div_eq_one_iff_eq hw0])
  rw [div_sub_one hw0,norm_div,hw,div_one] at ht
  have hs := pow_le_pow_left₀ (by norm_num) ht 2
  have hh := parallelogram_law_with_norm ℂ z w
  rw [hz,hw] at hh
  linarith only [hs,congrArg (fun x : ℝ => (k:ℝ)^2*x) hh,
    mul_nonneg (sq_nonneg (k:ℝ)) (sq_nonneg (2-‖z+w‖))]

end
end Paley.Raise

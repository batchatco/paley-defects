import PaleyAdaptivePrime

/-! Conversion of the integer bounds to an explicit exponential rate. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}

theorem log_two_interval : (125:ℝ)/192 ≤ Real.log 2 ∧ Real.log 2 ≤ 7/10 := by
  constructor
  · have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ -41/500+1)
      (Real.add_one_le_exp (-41/500)) 8
    rw [← Real.exp_nat_mul] at ha
    have hh : (2:ℝ)⁻¹ ≤ Real.exp ((8:ℕ)*(-41/500:ℝ)) := by
      refine le_trans ?_ ha
      norm_num
    have hh' := Real.log_le_log (by positivity) hh
    rw [Real.log_inv,Real.log_exp] at hh'
    norm_num at hh'
    linarith only [hh']
  · apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mpr
    have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/640+1)
      (Real.add_one_le_exp (7/640)) 64
    rw [← Real.exp_nat_mul,show ((64:ℕ):ℝ)*(7/640) = 7/10 by norm_num] at ha
    exact le_trans (by norm_num) ha

def logRoot (p : ℕ) := Real.log (p:ℝ) ^ (1/3 : ℝ)

theorem root_eq (hp : 1 < p) :
    0 < logRoot p ∧ (logRoot p)^3 = Real.log p := by
  have hl := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp)
  unfold logRoot
  refine ⟨Real.rpow_pos_of_pos hl _,?_⟩
  simpa only [one_div,Nat.cast_ofNat] using
    (Real.rpow_inv_natCast_pow hl.le (by decide : (3:ℕ) ≠ 0))

theorem choose_height (hp : 1 < p) :
    ∃ H : ℕ, 1 ≤ H ∧ p ≤ 2^(192*H^3) ∧
      (2:ℝ)*penalty H ≤ Real.exp (399/50*logRoot p+294/5) := by
  obtain ⟨hx,hx'⟩ := root_eq hp
  let H := ⌈logRoot p/5⌉₊
  have hl : logRoot p/5 ≤ (H:ℝ) := Nat.le_ceil _
  have hu : (H:ℝ) < logRoot p/5+1 := Nat.ceil_lt_add_one (by positivity)
  have hh : 1 ≤ H := by
    by_contra! hh
    rw [show H = 0 by omega,Nat.cast_zero] at hl
    linarith
  refine ⟨H,hh,?_,?_⟩
  · have hb : (p:ℝ) ≤ (2:ℝ)^(192*H^3) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow]
      push_cast
      have h := pow_le_pow_left₀ hx.le (show logRoot p ≤ 5*H by linarith) 3
      have ht := mul_le_mul_of_nonneg_right log_two_interval.1
        (show 0 ≤ (H:ℝ)^3 by positivity)
      linarith only [ht,h,hx']
    exact_mod_cast hb
  · unfold penalty
    push_cast
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    push_cast
    have h := mul_le_mul_of_nonneg_left log_two_interval.2
      (show 0 ≤ (57:ℝ)*H+27 by positivity)
    linarith only [hu,h]

end
end Paley.Raise

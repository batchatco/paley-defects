import PaleyUnequalSchedule

/-! Explicit conversion to the variable Y of Section 8. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}

variable {m : ℕ} {Y : ℝ}

theorem expense_bounds (hH : 1 ≤ H) :
    overhead H ≤ expense H ∧ expense H ≤ 2^(61*H+34) := by
  have hd := layers_pos H
  unfold expense
  refine ⟨Nat.le_mul_of_pos_left _ (by positivity),?_⟩
  calc
    _ ≤ 128*(2^(2*H+1))^3*2^(55*H+24) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (layers_upper hH) 3))
        (overhead_upper hH)
    _ = _ := by
      rw [show 61*H+34 = 7+(2*H+1)*3+(55*H+24) by omega,pow_add 2 (7+_),
        pow_add 2 7,pow_mul 2 (2*H+1)]
      rfl

theorem unequal_height (hY : 0 < Y) :
    ∃ H : ℕ, 1 ≤ H ∧ Real.exp (Y^3) ≤ (2:ℝ)^(48*H^3) ∧
      (expense H:ℝ) ≤ Real.exp (427/30*Y+133/2) := by
  let H := ⌈Y/3⌉₊
  have hl : Y/3 ≤ (H:ℝ) := Nat.le_ceil _
  have hu : (H:ℝ) < Y/3+1 := Nat.ceil_lt_add_one (by positivity)
  have hh : 1 ≤ H := by
    by_contra! hh
    rw [show H = 0 by omega,Nat.cast_zero] at hl
    linarith
  refine ⟨H,hh,?_,?_⟩
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_exp,Real.log_pow]
    push_cast
    have h := pow_le_pow_left₀ hY.le (show Y ≤ 3*H by linarith) 3
    have ht := mul_le_mul_of_nonneg_right log_two_interval.1
      (show 0 ≤ (H:ℝ)^3 by positivity)
    linarith only [ht,h,show 0 ≤ (H:ℝ)^3 by positivity]
  · apply le_trans (show (expense H:ℝ) ≤ 2^(61*H+34) by exact_mod_cast (expense_bounds hh).2)
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    have h := mul_le_mul_of_nonneg_left log_two_interval.2
      (show 0 ≤ (61:ℝ)*H+34 by positivity)
    linarith only [hu,h]

def ratioRoot (t m n : ℕ) : ℝ :=
  Real.log ((t:ℝ) / (m*n)) ^ (1/3:ℝ)

theorem ratio_eq (hm : 0 < m) (hn : 0 < n) (ht : m*n < t) :
    0 < ratioRoot t m n ∧ Real.exp ((ratioRoot t m n)^3) = (t:ℝ)/(m*n) := by
  have hl : 1 < (t:ℝ)/(m*n) := (one_lt_div (by positivity)).mpr (by exact_mod_cast ht)
  have h := Real.log_pos hl
  unfold ratioRoot
  refine ⟨Real.rpow_pos_of_pos h _,?_⟩
  rw [show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow h.le (by decide),Real.exp_log (by linarith)]

end
end Paley.Raise

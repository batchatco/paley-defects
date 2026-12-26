import PaleyPhaseRow

/-! Passing from a subgroup penalty to all fixed-order multiplicative characters. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]
variable {χ : MulChar (ZMod p) ℂ}

variable {H y t : ℕ}

omit [Fact p.Prime] in
theorem phase_room (hH : 1 ≤ H) (hk : 1 ≤ k) (hy : 2 ≤ y)
    (hp : p ≤ y^3) (hl : y^3 < 2^3*p) (ht : p ≤ 2*k*t)
    (hn : k^2*penalty H*y ≤ p) : 4*reserve H*(y*y) < t := by
  have h1 : k^2*penalty H ≤ y^2 := by
    rw [show (3:ℕ) = 2+1 by rfl,pow_succ] at hp
    exact Nat.le_of_mul_le_mul_right (hn.trans hp) (by omega)
  have hd := Nat.mul_lt_mul_of_pos_left (penalty_bounds hH).2.2
    (by positivity : 0 < k^2)
  rw [← mul_pow] at hd
  have h2 : k*(128*reserve H) < y := by
    by_contra! h
    exact (hd.trans_le h1).not_ge (Nat.pow_le_pow_left h _)
  have h3 := Nat.mul_lt_mul_of_pos_right h2 (show 0 < y*y by positivity)
  apply Nat.lt_of_mul_lt_mul_left (a := 16*k)
  linarith only [h3,hl,ht,Nat.zero_le (k*reserve H*y*y)]

omit [Fact p.Prime] in
theorem phase_trim {m : ℕ} {z : ℝ} (hl : y^3 < 2^3*p)
    (hc : 2*((k:ℝ)^2*penalty H) ≤ Real.exp z)
    (hm : (p:ℝ)^(1/3:ℝ)*Real.exp z ≤ m) : k^2*penalty H*y ≤ m := by
  have h := pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left hc (show 0 ≤ (p:ℝ)^(1/3:ℝ) by positivity)).trans hm) 3
  have hr : ((p:ℝ)^(1/3:ℝ))^3 = p := by
    simpa only [one_div,Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) p) (by decide : (3:ℕ) ≠ 0)
  rw [mul_pow,hr,mul_comm] at h
  have hh : (2*(k^2*penalty H))^3*p ≤ m^3 := by exact_mod_cast h
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow] at hh ⊢
  linarith only [hh,Nat.mul_le_mul_left ((k^2*penalty H)^3) hl.le]

end
end Paley.Raise

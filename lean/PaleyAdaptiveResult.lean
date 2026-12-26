import PaleyAdaptiveLog

/-! Clique and row-wise quadratic gap at the cube-root logarithmic scale. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

variable {H m : ℕ} {z : ℝ}

omit [Fact p.Prime] in
theorem size_of_real (hp : 1 < p) (hh : (2:ℝ)*penalty H ≤ Real.exp z)
    (hm : (p:ℝ)^(1/3:ℝ)*Real.exp z ≤ m) : cubeSize H p ≤ m^3 := by
  have h := pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (p:ℝ)^(1/3:ℝ) by positivity)).trans hm) 3
  have hr : ((p:ℝ)^(1/3:ℝ))^3 = p := by
    simpa only [one_div,Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) p) (by decide : (3:ℕ) ≠ 0)
  rw [mul_pow,hr,mul_comm] at h
  unfold cubeSize
  exact_mod_cast h

theorem clique_rate (hp : p ≠ 2) (A : Finset (ZMod p))
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    (A.card:ℝ) < (p:ℝ)^(1/3:ℝ)*Real.exp (399/50*logRoot p+294/5) := by
  have hp' := (Fact.out : p.Prime).one_lt
  obtain ⟨H,hh,hu,hz⟩ := choose_height hp'
  exact lt_of_not_ge (fun h => (cube_clique hp hh hu A hc).not_ge (size_of_real hp' hz h))

theorem quadratic_rate (hp : p ≠ 2) (A B : Finset (ZMod p))
    (hz : 399/50*logRoot p+294/5 ≤ z)
    (ha : (p:ℝ)^(1/3:ℝ)*Real.exp z ≤ A.card)
    (hb : (p:ℝ)^(1/3:ℝ)*Real.exp z ≤ B.card) :
    (A.card:ℝ)*B.card*Real.exp (-z) ≤ (qgap A B : ℝ) := by
  have hp' := (Fact.out : p.Prime).one_lt
  obtain ⟨H,hh,hu,hc⟩ := choose_height hp'
  have hw := hc.trans (Real.exp_le_exp.mpr hz)
  have ht := cube_quadratic hp hh hu A B (size_of_real hp' hw ha) (size_of_real hp' hw hb)
  have hr : 2*(A.card:ℝ)*B.card ≤ (penalty H:ℝ)*qgap A B := by exact_mod_cast ht
  have hd : 0 < (penalty H:ℝ) := by unfold penalty; positivity
  have hq : 0 ≤ (qgap A B:ℝ) :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) hr) hd
  rw [Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos z)).mpr
  linarith only [mul_le_mul_of_nonneg_right hw hq,hr,
    (show 0 ≤ (A.card:ℝ)*B.card by positivity)]


omit [Fact p.Prime] in
theorem small_root (hp : 1 < p) (hs : logRoot p ≤ 5) :
    (p:ℝ) < (p:ℝ)^(1/3:ℝ)*Real.exp (20*logRoot p) := by
  obtain ⟨hx,hx'⟩ := root_eq hp
  have hh := pow_le_pow_left₀ hx.le hs 2
  have ht := mul_le_mul_of_nonneg_left hh hx.le
  rw [Real.rpow_def_of_pos (by positivity),← Real.exp_add]
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_exp]
  linarith only [ht,hx,hx']

theorem clique_cube_log (hp : p ≠ 2) (A : Finset (ZMod p))
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    (A.card:ℝ) < (p:ℝ)^(1/3:ℝ)*Real.exp (20*(Real.log p)^(1/3:ℝ)) := by
  by_cases hs : logRoot p ≤ 5
  · have ha : A.card ≤ p := by simpa [ZMod.card] using card_le_univ A
    exact (Nat.cast_le.mpr ha).trans_lt (small_root (Fact.out : p.Prime).one_lt hs)
  exact (clique_rate hp A hc).trans_le (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show 399/50*logRoot p + 294/5 ≤ 20*logRoot p by linarith))
    (by positivity))

theorem quadratic_cube_log (hp : p ≠ 2) (A B : Finset (ZMod p))
    (ha : (p:ℝ)^(1/3:ℝ)*Real.exp (20*logRoot p) ≤ A.card)
    (hb : (p:ℝ)^(1/3:ℝ)*Real.exp (20*logRoot p) ≤ B.card) :
    (A.card:ℝ)*B.card*Real.exp (-(20*logRoot p)) ≤ (qgap A B:ℝ) := by
  have hs : 5 < logRoot p := by
    by_contra! h
    have hm : A.card ≤ p := by simpa [ZMod.card] using card_le_univ A
    exact (small_root (Fact.out : p.Prime).one_lt h).not_ge (ha.trans (Nat.cast_le.mpr hm))
  exact quadratic_rate hp A B (by linarith) ha hb

end
end Paley.Raise

import PaleySharpDefect

/-! Choose all constants with strict slack. U controls the cubic term
in the logarithm of the cutoff, C controls the cost in the gap. -/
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

theorem choose_rates (hu : 0 < U) (hc : 0 < C) (ht : 12*log 4*U < C^3) :
    ∃ δ τ a g b, Rates δ τ a g ∧ 0 < b ∧ b < C ∧ U < g*b^3 := by
  obtain ⟨b,hb,h1,h2⟩ := exists_pow_btwn (by decide : 3 ≠ 0) ht (by positivity)
  have hbc := (pow_lt_pow_iff_left₀ hb.le hc.le (by decide : 3 ≠ 0)).mp h2
  have h3 : log 4 < b^3/(12*U) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨τ,h4,h5⟩ := exists_between h3
  have ht' : 0 < τ := (log_pos (by norm_num : (1:ℝ) < 4)).trans h4
  have h6 : U/b^3 < 1/(12*τ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [(lt_div_iff₀ (by positivity)).mp h5]
  obtain ⟨g,h7,h8⟩ := exists_between h6
  have h9 : 1/2 < 1-6*τ*g := by
    linarith only [(lt_div_iff₀ (by positivity)).mp h8]
  obtain ⟨a,ha,ha'⟩ := exists_between h9
  let δ := min (1/100) ((τ-log 4)/60)
  have hd : 0 < δ := lt_min (by norm_num) (by linarith)
  refine ⟨δ,τ,a,g,b,⟨hd,min_le_left _ _,?_,ha,lt_trans (by positivity) h7,
    by linarith⟩,hb,hbc,(div_lt_iff₀ (by positivity)).mp h7⟩
  linarith only [show δ ≤ (τ-log 4)/60 from min_le_right _ _]

theorem choose_index (r : Rates δ τ a g) (hb : 0 < b) (hY : 1 ≤ Y)
    (h1 : 2*τ ≤ b*Y) (h2 : level τ I ≤ b*Y) :
    ∃ i ≥ I, b*Y ≤ level τ i ∧ level τ i ≤ b*Y+1 ∧
      (i:ℝ)+1 ≤ (b^2+2)*Y^2 := by
  let i := ⌈(b*Y)^2/(4*τ)⌉₊
  have ht := r.positive.1
  have hi : (b*Y)^2/(4*τ) ≤ i := Nat.le_ceil _
  have hi' : (i:ℝ) < (b*Y)^2/(4*τ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hl := (div_le_iff₀ (by positivity)).mp hi
  have hh := (lt_div_iff₀ (by positivity)).mp
    (show (i:ℝ)-1 < (b*Y)^2/(4*τ) by linarith)
  have hz : 0 ≤ level τ i := sqrt_nonneg _
  have hz' := level_sq ht i
  have ha : b*Y ≤ level τ i := by nlinarith
  refine ⟨i,?_,ha,?_,?_⟩
  · have hs := pow_le_pow_left₀ (show 0 ≤ level τ I from sqrt_nonneg _) (h2.trans ha) 2
    rw [level_sq ht,level_sq ht] at hs
    exact_mod_cast (le_of_mul_le_mul_left hs (by positivity))
  · nlinarith
  · have hy : (0:ℝ) < i := lt_of_lt_of_le (by positivity) hi
    have hi0 : 1 ≤ i := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hy)
    have hi1 : (1:ℝ) ≤ i := by exact_mod_cast hi0
    nlinarith [mul_le_mul_of_nonneg_right r.tau_one (sub_nonneg.mpr hi1)]

end
end Paley.Raise

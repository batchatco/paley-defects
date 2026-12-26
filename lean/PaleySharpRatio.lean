import PaleySharpUniform

/-! Section 8, first assertion with the exact threshold. -/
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

def critical (U : ℝ) := (12*log 4*U)^(1/3:ℝ)

theorem above_critical (hu : 0 < U) (hc : critical U < C) :
    0 < C ∧ 12*log 4*U < C^3 := by
  have h := log_pos (show (1:ℝ) < 4 by norm_num)
  have h1 : 0 < critical U := by unfold critical; positivity
  have h2 := h1.trans hc
  unfold critical at hc
  rw [show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,
    rpow_inv_lt_iff_of_pos (by positivity) h2.le (by norm_num),rpow_natCast] at hc
  exact ⟨h2,hc⟩

theorem theorem_six_defect (hc : (12*log 4)^(1/3:ℝ) < C) :
    ∃ X₀ : ℝ, ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p))
      (G : Subgroup (ZMod p)ˣ) (u : ZMod p → (ZMod p)ˣ),
      let t := Nat.card G
      let X := log ((t:ℝ)/(A.card*B.card))
      let Y := X^(1/3:ℝ)
      0 < A.card → 0 < B.card → 2*t ≤ p → X₀ ≤ X →
      C*Y ≤ min (log B.card) (log ((A.card:ℝ)^2*B.card/t)) →
      (A.card:ℝ)*B.card*exp (-(C*Y)) ≤ (defect A B G u:ℝ) := by
  obtain ⟨h0,h1⟩ := above_critical (by norm_num : (0:ℝ) < 1)
    (show critical 1 < C by simpa only [critical,mul_one] using hc)
  obtain ⟨Y₀,hY⟩ := eventually_atTop.mp (uniform_defect (by norm_num) h0 h1)
  refine ⟨(max 1 Y₀)^3,?_⟩
  intro p hp A B G u t X Y hm hn ht hx hs
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hY' : 0 < Y := by unfold Y; positivity
  have h3 : Y^3 = X := by
    unfold Y
    rw [show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,
      rpow_inv_natCast_pow hx'.le (by decide)]
  have ht' : 0 < t := Nat.card_pos
  have he : exp X = (t:ℝ)/(A.card*B.card) := exp_log (by positivity)
  have hu : A.card*B.card ≤ t := by
    have h := one_le_exp hx'.le
    rw [he,one_le_div (by positivity)] at h
    exact_mod_cast h
  have hy : Y₀ ≤ Y := (le_max_right _ _).trans
    ((pow_le_pow_iff_left₀ (by positivity) hY'.le (by decide : 3 ≠ 0)).mp (hx.trans_eq h3.symm))
  apply hY Y hy p A B G u hm hu ht
  · rw [one_mul,h3,he,mul_div_cancel₀ _ (by positivity)]
  · exact (exp_le_exp.mpr (le_min_iff.mp hs).1).trans_eq (exp_log (by positivity))
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < t)).mp
    exact (exp_le_exp.mpr (le_min_iff.mp hs).2).trans_eq (exp_log (by positivity))

end
end Paley.Raise

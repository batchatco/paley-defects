import PaleySharpCapacity

/-! One uniform choice of the initial dimension for each large Y. -/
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

theorem uniform_profile (hu : 0 < U) (hc : 0 < C) (ht : 12*log 4*U < C^3) :
    ∀ᶠ Y : ℝ in atTop, ∃ δ τ a g I i,
      Rates δ τ a g ∧ (∀ j ≥ I, Ready δ τ a g (level τ j) j) ∧ I ≤ i ∧
      (sharpExpense i (level τ i):ℝ) ≤ exp (C*Y) ∧
      27*((i:ℝ)+1)*exp (U*Y^3) ≤ potential g (level τ i) (level τ I) := by
  obtain ⟨δ,τ,a,g,b,r,hb,hc',hu'⟩ := choose_rates hu hc ht
  obtain ⟨I,hI⟩ := ready_eventually r
  have h : Tendsto (fun x : ℝ => b*x) atTop atTop := tendsto_id.const_mul_atTop hb
  filter_upwards [eventually_ge_atTop (1:ℝ),h.eventually_ge_atTop (2*τ),
    h.eventually_ge_atTop (level τ I),
    exp_dominates (sub_pos.mpr hc') (384*(b^2+2)^4*exp 1) 8,
    exp_dominates (sub_pos.mpr hu') (27*(b^2+2)*exp (g*level τ I^3)) 2]
      with Y hY h1 h2 hex hpot
  obtain ⟨i,hi,h3,h4,h5⟩ := choose_index r hb hY h1 h2
  exact ⟨δ,τ,a,g,I,i,r,hI,hi,expense_limit (hI i hi).pos h5 h4 hex,
    potential_limit r.pos hu' hY h3 hb h5 hpot⟩

theorem uniform_defect (hu : 0 < U) (hc : 0 < C) (ht : 12*log 4*U < C^3) :
    ∀ᶠ Y : ℝ in atTop, ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p))
      (G : Subgroup (ZMod p)ˣ) (c : ZMod p → (ZMod p)ˣ),
      0 < A.card → A.card*B.card ≤ Nat.card G → 2*Nat.card G ≤ p →
      (Nat.card G:ℝ) ≤ A.card*(B.card:ℝ)*exp (U*Y^3) →
      exp (C*Y) ≤ B.card → exp (C*Y)*Nat.card G ≤ (A.card:ℝ)^2*B.card →
      (A.card:ℝ)*B.card*exp (-(C*Y)) ≤ (defect A B G c:ℝ) := by
  filter_upwards [uniform_profile hu hc ht] with Y h
  obtain ⟨δ,τ,a,g,I,i,r,hI,hi,he,hf⟩ := h
  intro p hp A B G c hm hl hk hx hn ha
  have hd := sharp_defect r hI hi A B G c hm (Nat.cast_le.mp (he.trans hn)) hl
    (by linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 27*((i:ℝ)+1) by positivity),
      mul_le_mul_of_nonneg_left hf (show 0 ≤ (A.card:ℝ)*B.card by positivity)]) hk
    (by exact_mod_cast (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (Nat.card G))).trans ha)
  rw [exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos _)).mpr
  rw [mul_comm (↑(defect A B G c) : ℝ)]
  exact le_trans (by exact_mod_cast hd :
      (A.card:ℝ)*B.card ≤ (sharpExpense i (level τ i):ℝ)*defect A B G c)
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

end
end Paley.Raise

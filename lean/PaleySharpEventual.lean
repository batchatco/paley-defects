import PaleySharpPlan

/-! Uniformity comes from one lower threshold on the dimension. -/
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

theorem exp_dominates (ha : 0 < a) (c : ℝ) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, c*x^k ≤ exp (a*x) := by
  have h : Tendsto (fun x : ℝ => a*x) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  filter_upwards [eventually_gt_atTop (0:ℝ),
    h.eventually ((tendsto_exp_div_pow_atTop k).eventually_ge_atTop (c/a^k))] with x hx hh
  change c/a^k ≤ exp (a*x)/(a*x)^k at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow] at hh
  apply le_of_mul_le_mul_right _ (show 0 < a^k by positivity)
  linarith only [hh]

theorem Rates.tau_one (r : Rates δ τ a g) : 1 ≤ τ := by
  have ht := r.tau
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at ht
  norm_num at ht
  linarith only [ht,log_two_interval.1,r.eps]

theorem level_tendsto (ht : 0 < τ) : Tendsto (level τ) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (show 0 < 4*τ by positivity))

theorem ready_eventually (r : Rates δ τ a g) :
    ∃ I : ℕ, ∀ i ≥ I, Ready δ τ a g (level τ i) i := by
  have hd := r.eps
  have ht := r.positive.1
  have h := level_tendsto ht
  have h1 := h.const_mul_atTop hd
  have h2 := h.const_mul_atTop (show 0 < 1-a-6*τ*g by linarith [r.slack])
  have h3 := tendsto_exp_atTop.comp (h.const_mul_atTop (by norm_num : (0:ℝ) < 1/2))
  have h4 := tendsto_exp_atTop.comp (h.const_mul_atTop (sub_pos.mpr r.positive.2.2.1))
  apply eventually_atTop.mp
  filter_upwards [h.eventually_ge_atTop 1,h1.eventually_ge_atTop (4*τ),
    h2.eventually_ge_atTop (log 40),h3.eventually_ge_atTop 8,
    h4.eventually_ge_atTop (256/δ),h3.eventually_ge_atTop (1/δ),
    h.eventually (exp_dominates (sub_pos.mpr r.slope) (256/δ) 4)]
      with i hz hm hc he hn hd' hp
  let z := level τ i
  change 8 ≤ exp (1/2*z) at he
  change 1/δ ≤ exp (1/2*z) at hd'
  change 256/δ ≤ exp ((1-a)*z) at hn
  change 256/δ*z^4 ≤ exp ((a-1/2)*z) at hp
  change 1 ≤ z at hz
  change 4*τ ≤ δ*z at hm
  have hz' : z^2 = 4*τ*i := level_sq ht i
  have hpos : 0 < z := by linarith
  rw [show 1/2*z = z/2 by ring] at he hd'
  refine ⟨hpos,hm,hc,?_,?_,?_,?_⟩
  · unfold fracAt
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  · have hi : (i:ℝ)+1 ≤ 2*z^2 := by
      nlinarith [mul_le_mul_of_nonneg_right r.tau_one (Nat.cast_nonneg i)]
    rw [div_mul_eq_mul_div,div_le_iff₀ hd] at hp
    change 64*((i:ℝ)+1)^2 ≤ δ*exp ((a-1/2)*z)
    linarith only [pow_le_pow_left₀ (by positivity) hi 2,hp]
  · rw [div_le_iff₀ hd] at hn
    exact hn.trans_eq (mul_comm _ _)
  · have hi : z ≤ δ*i := by
      apply le_of_mul_le_mul_left _ (show 0 < 4*τ by positivity)
      linarith only [congrArg (fun u : ℝ => δ*u) hz',mul_le_mul_of_nonneg_right hm hpos.le]
    change exp (-δ*i) ≤ δ*exp (-(z/2))
    apply le_trans (exp_le_exp.mpr (show -δ*i ≤ -z by linarith))
    rw [show -z = -(z/2)+ -(z/2) by ring,exp_add]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [(div_le_iff₀ hd).mp hd']

end
end Paley.Raise

import PaleySharpApply

/-! Theorem 6, equation (11), for complex characters whose order divides k. -/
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
variable {γ : ℝ}

theorem theorem_six_character (hk : 1 ≤ k) (hg : 1/3 < γ) (hu : γ < 1/2)
    (hc : (12*(1-2*γ)*log 4)^(1/3:ℝ) < c) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ (χ : MulChar (ZMod p) ℂ), χ^k = 1 → χ ≠ 1 →
      ∀ A B : Finset (ZMod p), (p:ℝ)^γ ≤ A.card → (p:ℝ)^γ ≤ B.card →
        (A.card:ℝ)*B.card*exp (-(c*logRoot p)) ≤ characterGap χ A B := by
  have hcrit : critical (1-2*γ) < c := by
    unfold critical
    rwa [mul_right_comm (12:ℝ)]
  obtain ⟨C,hC,hc'⟩ := exists_between hcrit
  obtain ⟨N,hN⟩ := scale_defect hg.le hu (le_refl 0) hC (Or.inl hg) hk
  obtain ⟨M,hM⟩ := root_eventually (log (8*(k:ℝ)^2)/(c-C))
  refine ⟨max N M,?_⟩
  intro p hp hnm χ hχ hne A B ha hb
  obtain ⟨hn,hm⟩ := max_le_iff.mp hnm
  have hp' := hp.out.pos
  have hbn : B.Nonempty := card_pos.mp (by
    exact_mod_cast (show (0:ℝ) < B.card from lt_of_lt_of_le (by positivity) hb))
  obtain ⟨u,hd⟩ := phase_defect hk hχ A B hbn
  obtain ⟨ht,ht'⟩ := phase_kernel hk hχ hne
  have h := hN p hn A B χ.toUnitHom.ker u ht' ht (by simpa using ha) (by simpa using hb)
  have hi := (div_le_iff₀ (sub_pos.mpr hc')).mp (hM p hm hp.out.one_lt)
  have hj : 8*(k:ℝ)^2*exp (-(c*logRoot p)) ≤ exp (-(C*logRoot p)) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_exp,log_exp]
    linarith only [hi]
  apply le_of_mul_le_mul_left _ (show 0 < 8*(k:ℝ)^2 by positivity)
  linarith only [h,hd,mul_le_mul_of_nonneg_left hj
    (show 0 ≤ (A.card:ℝ)*B.card by positivity)]

theorem coefficient_seventy :
    (12*(1-2*(49/100))*log 4)^(1/3:ℝ) < 70/100 := by
  have h := log_pos (by norm_num : (1:ℝ) < 4)
  rw [show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,
    rpow_inv_lt_iff_of_pos (by norm_num; positivity) (by norm_num) (by norm_num),
    rpow_natCast,show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  linarith only [log_two_interval.2]

end
end Paley.Raise

import PaleyPhaseResult

/-! Quantifiers for the asymptotic statements, with the constants
obtained here. The threshold is independent of the sets and character. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

variable {γ c : ℝ}

omit [Fact p.Prime] in
theorem root_eventually (b : ℝ) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → 1 < p → b ≤ logRoot p := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp ((max 1 b)^3))
  refine ⟨N,fun p hp hp' => ?_⟩
  obtain ⟨hx,hx'⟩ := root_eq hp'
  have h := Real.log_le_log (Real.exp_pos _) (hN.le.trans (Nat.cast_le.mpr hp))
  rw [Real.log_exp,← hx'] at h
  exact (le_max_right (1:ℝ) b).trans ((pow_le_pow_iff_left₀
    (by positivity) hx.le (by decide : 3 ≠ 0)).mp h)

omit [Fact p.Prime] in
theorem absorb_power (hp : 1 < p) (hg : 1/3 < γ) (hx : 1 ≤ logRoot p)
    (hb : c/(γ-1/3) ≤ logRoot p) :
    (p:ℝ)^(1/3:ℝ)*Real.exp (c*logRoot p) ≤ (p:ℝ)^γ := by
  have h := (div_le_iff₀ (by linarith : 0 < γ-1/3)).mp hb
  have h1 : c ≤ (logRoot p)^2*(γ-1/3) :=
    h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))
  have hh := mul_le_mul_of_nonneg_right h1 (root_eq hp).1.le
  have h2 : (0:ℝ) < p := by positivity
  rw [Real.rpow_def_of_pos h2,Real.rpow_def_of_pos h2,← Real.exp_add,Real.exp_le_exp]
  rw [← (root_eq hp).2]
  linarith only [hh]

theorem character_asymptotic (hk : 1 ≤ k) (hg : 1/3 < γ) (hc : 399/50 < c) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ (χ : MulChar (ZMod p) ℂ), χ^k = 1 → χ ≠ 1 →
      ∀ A B : Finset (ZMod p), (p:ℝ)^γ ≤ A.card → (p:ℝ)^γ ≤ B.card →
        (A.card:ℝ)*B.card*Real.exp (-(c*logRoot p)) ≤ characterGap χ A B := by
  let b := (Real.log (4*(k:ℝ)^2)+294/5)/(c-399/50)
  obtain ⟨N,hN⟩ := root_eventually (max b (max 1 (c/(γ-1/3))))
  refine ⟨N,?_⟩
  intro p hp hpn χ hχ hne A B ha hb
  obtain ⟨h1,h2⟩ := max_le_iff.mp (hN p hpn hp.out.one_lt)
  have ht := absorb_power hp.out.one_lt hg (max_le_iff.mp h2).1 (max_le_iff.mp h2).2
  apply character_rate hk hχ hne A B _ (ht.trans ha) (ht.trans hb)
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp]
  have hi := (div_le_iff₀ (by linarith : 0 < c-399/50)).mp h1
  linarith only [hi]


theorem clique_asymptotic (hc : 399/50 < c) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p ≠ 2 →
      ∀ A : Finset (ZMod p),
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) →
      (A.card:ℝ) < (p:ℝ)^(1/3:ℝ)*Real.exp (c*logRoot p) := by
  obtain ⟨N,hN⟩ := root_eventually ((294/5)/(c-399/50))
  refine ⟨N,?_⟩
  intro p hp hn h2 A ha
  have hi := (div_le_iff₀ (by linarith : 0 < c-399/50)).mp (hN p hn hp.out.one_lt)
  exact (clique_rate h2 A ha).trans_le (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hi])) (by positivity))

theorem unequal_asymptotic (hc : 427/30 < c) (A B : Finset (ZMod p))
    (G : Subgroup (ZMod p)ˣ) (u : ZMod p → (ZMod p)ˣ)
    (hm : 0 < A.card) (hn : 0 < B.card)
    (ht : A.card*B.card < Nat.card G) (hp : 2*Nat.card G ≤ p)
    {Y : ℝ} (hy : Y = ratioRoot (Nat.card G) A.card B.card)
    (hl : (133/2)/(c-427/30) ≤ Y) (hb : c*Y ≤ Real.log B.card)
    (ha : c*Y ≤ Real.log ((A.card:ℝ)^2*B.card/Nat.card G)) :
    (A.card:ℝ)*B.card*Real.exp (-(c*Y)) ≤ (defect A B G u : ℝ) := by
  have ht' : 0 < Nat.card G := Nat.card_pos
  have hh := (div_le_iff₀ (by linarith : 0 < c-427/30)).mp hl
  apply unequal_rate A B G u hm hn ht hp hy (by linarith only [hh])
  · exact (Real.exp_le_exp.mpr hb).trans_eq (Real.exp_log (by positivity))
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < Nat.card G)).mp
    exact (Real.exp_le_exp.mpr ha).trans_eq (Real.exp_log (by positivity))

end
end Paley.Raise

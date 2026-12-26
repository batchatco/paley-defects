import PaleyUnequalLog

/-! A version of the first assertion of Theorem 6 with a larger constant
and an explicit threshold. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

variable {Y z : ℝ}

theorem unequal_rate (A B : Finset (ZMod p)) (G : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (hm : 0 < A.card) (hn : 0 < B.card)
    (ht : A.card*B.card < Nat.card G) (hp : 2*Nat.card G ≤ p)
    (hy : Y = ratioRoot (Nat.card G) A.card B.card)
    (hz : 427/30*Y+133/2 ≤ z) (hb : Real.exp z ≤ B.card)
    (ha : Real.exp z * (Nat.card G:ℝ) ≤ (A.card:ℝ)^2*B.card) :
    (A.card:ℝ)*B.card*Real.exp (-z) ≤ (defect A B G c:ℝ) := by
  subst Y
  obtain ⟨hY,hx⟩ := ratio_eq hm hn ht
  obtain ⟨H,hH,hu,hc⟩ := unequal_height hY
  rw [hx] at hu
  have hu' := (div_le_iff₀ (by positivity : (0:ℝ) < (A.card:ℝ)*B.card)).mp hu
  rw [mul_comm] at hu'
  have hw := hc.trans (Real.exp_le_exp.mpr hz)
  have hle := (Nat.cast_le (α := ℝ)).mp (hw.trans hb)
  have ho := (expense_bounds hH).1.trans hle
  have hi := (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) (Nat.card G))).trans ha
  have h := unequal_defect A B G c hH hm ho ht.le (by exact_mod_cast hu') hp
    (by exact_mod_cast hi)
  rw [Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos z)).mpr
  rw [mul_comm (↑(defect A B G c) : ℝ)]
  exact le_trans (by exact_mod_cast h : (A.card:ℝ)*B.card ≤ (expense H:ℝ)*defect A B G c)
    (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _))

theorem unequal_twenty (A B : Finset (ZMod p)) (G : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (hm : 0 < A.card) (hn : 0 < B.card)
    (ht : A.card*B.card < Nat.card G) (hp : 2*Nat.card G ≤ p)
    (hy : Y = ratioRoot (Nat.card G) A.card B.card)
    (hl : 12 ≤ Y) (hb : 20*Y ≤ Real.log B.card)
    (ha : 20*Y ≤ Real.log ((A.card:ℝ)^2*B.card/Nat.card G)) :
    (A.card:ℝ)*B.card*Real.exp (-(20*Y)) ≤ (defect A B G c:ℝ) := by
  have ht' : 0 < Nat.card G := Nat.card_pos
  apply unequal_rate A B G c hm hn ht hp hy (by linarith)
  · exact (Real.exp_le_exp.mpr hb).trans_eq (Real.exp_log (by positivity))
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < Nat.card G)).mp
    exact (Real.exp_le_exp.mpr ha).trans_eq (Real.exp_log (by positivity))

end
end Paley.Raise

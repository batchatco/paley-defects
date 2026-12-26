import PaleySharpStart

/-! The defect inequality at any admissible initial dimension. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}
open Real
variable {i I : ℕ}

variable [Fact p.Prime]

theorem sharp_defect (r : Rates δ τ a g)
    (ready : ∀ j ≥ I, Ready δ τ a g (level τ j) j) (hi : I ≤ i)
    (A B : Finset (ZMod p)) (G : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (hm : 0 < A.card)
    (hn : sharpExpense i (level τ i) ≤ B.card) (ht : A.card*B.card ≤ Nat.card G)
    (hu : 27*((i:ℝ)+1)*Nat.card G ≤
      A.card*(B.card:ℝ)*potential g (level τ i) (level τ I)) (hp : 2*Nat.card G ≤ p)
    (ha : sharpExpense i (level τ i)*Nat.card G ≤ A.card^2*B.card) :
    A.card*B.card ≤ sharpExpense i (level τ i)*defect A B G c := by
  obtain ⟨hk,hf,_⟩ := start_factors r (ready i hi)
  have h0 : 0 < labelFactor i (level τ i) := by
    have : 0 < (i+1)^2 := by positivity
    omega
  have hn' : labelFactor i (level τ i) ≤ B.card :=
    (Nat.le_mul_of_pos_left _ (show 0 < 128*(i+1)^3 by positivity)).trans hn
  obtain ⟨e,he,he1,he2⟩ := width_choice h0 hn'
  obtain ⟨J,hj,hj'⟩ := pole_choice hm
    ((Nat.le_mul_of_pos_right _ (h0.trans_le hn')).trans ht) (Nat.succ_pos i)
  obtain ⟨hw,hs,hr,hm',hc⟩ := uneq_bounds (Nat.succ_pos i) hk hf hm
    (h0.trans_le hn') ht ha he1 he2 hj hj'
  have hl : 3*(J:ℝ) ≤ B.card*potential g (level τ i) (level τ I) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < A.card by positivity)
    have h : (A.card:ℝ)*J ≤ 9*((i:ℝ)+1)*Nat.card G := by exact_mod_cast hj'
    linarith only [hu,h]
  have w := sharp_schedule r ready hi he he1 hp hw hs hr hl
  exact uneq_cost he2 hj w.order hm' hc (w.gap A c)

end
end Paley.Raise

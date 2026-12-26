import PaleySharpClique
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! The three conclusions of Theorem 6 using only Mathlib definitions
in their statements. -/
open Finset Real Paley.Raise
open scoped Classical
namespace PaperCheck

theorem printed_six {C : ℝ} (hc : (12*log 4)^(1/3:ℝ) < C) :
    ∃ X₀ : ℝ, ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p))
      (H : Subgroup (ZMod p)ˣ) (c : ZMod p → (ZMod p)ˣ),
      let m : ℝ := A.card
      let n : ℝ := B.card
      let t : ℝ := Nat.card H
      let X := log (t/(m*n))
      let Y := X^(1/3:ℝ)
      A.Nonempty → B.Nonempty → H ≠ ⊤ → X₀ ≤ X →
      C*Y ≤ min (log n) (log (m^2*n/t)) →
      m*n*exp (-(C*Y)) ≤
        ((∑ a ∈ A, (B.filter fun b => a+b ≠ 0 ∧
          ¬ ∃ h : H, a+b = ↑(c a*h.val)).card : ℕ) : ℝ) := by
  obtain ⟨X₀,h⟩ := theorem_six_defect hc
  refine ⟨X₀,?_⟩
  intro p hp A B H c m n t X Y ha hb hh hx hy
  exact h p A B H c (card_pos.mpr ha) (card_pos.mpr hb) (Paley.proper_size H hh).le hx hy

theorem printed_11 {k : ℕ} {γ c : ℝ} (hk : 2 ≤ k) (hg : 1/3 < γ) (hu : γ < 1/2)
    (hc : (12*(1-2*γ)*log 4)^(1/3:ℝ) < c) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ = k →
      ∀ A B : Finset (ZMod p), (p:ℝ)^γ ≤ A.card → (p:ℝ)^γ ≤ B.card →
        exp (-(c*(log p)^(1/3:ℝ))) ≤
          ((A.card:ℝ)*B.card - ∑ a ∈ A, ‖∑ b ∈ B, χ (a+b)‖) /
            ((A.card:ℝ)*B.card) := by
  obtain ⟨N,hN⟩ := theorem_six_character (show 1 ≤ k by omega) hg hu hc
  refine ⟨N,?_⟩
  intro p hp hn χ ho A B ha hb
  have hχ : χ ≠ 1 := by
    intro he
    rw [he,orderOf_one] at ho
    omega
  have ht := hN p hn χ (by rw [← ho,pow_orderOf_eq_one]) hχ A B ha hb
  have hp' := hp.out.pos
  have hpos : (0:ℝ) < (p:ℝ)^γ := by positivity
  rw [le_div_iff₀ (mul_pos (hpos.trans_le ha) (hpos.trans_le hb)),mul_comm]
  exact ht

theorem printed_070 {k : ℕ} (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ = k →
      ∀ A B : Finset (ZMod p), (p:ℝ)^(0.49:ℝ) ≤ A.card → (p:ℝ)^(0.49:ℝ) ≤ B.card →
        exp (-(0.70*(log p)^(1/3:ℝ))) ≤
          ((A.card:ℝ)*B.card - ∑ a ∈ A, ‖∑ b ∈ B, χ (a+b)‖) /
            ((A.card:ℝ)*B.card) := by
  rw [show (0.49:ℝ) = 49/100 by norm_num,show (0.70:ℝ) = 70/100 by norm_num]
  exact printed_11 hk (by norm_num) (by norm_num) coefficient_seventy

theorem printed_12 :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
      ∃ G : SimpleGraph (ZMod p),
        (∀ x y, G.Adj x y ↔ x ≠ y ∧ IsSquare (x-y)) ∧
        (G.cliqueNum:ℝ) < (p:ℝ)^(1/3:ℝ)*exp (0.595*(log p)^(1/3:ℝ)) := by
  obtain ⟨N,hN⟩ := sharp_clique coefficient_clique
  refine ⟨N,?_⟩
  intro p hp hn h4
  have hneg : IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff,ZMod.card]
    omega
  let G : SimpleGraph (ZMod p) := {
    Adj := fun x y => x ≠ y ∧ IsSquare (x-y)
    symm := by
      constructor
      intro x y h
      exact ⟨Ne.symm h.1,by rw [show y-x = -1*(x-y) by ring]; exact hneg.mul h.2⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨G,fun x y => Iff.rfl,?_⟩
  obtain ⟨A,ha⟩ := G.exists_isNClique_cliqueNum
  rw [← ha.card_eq,show (0.595:ℝ) = 595/1000 by norm_num]
  exact hN p hn (by omega) A (fun x hx y hy hxy => (ha.isClique hx hy hxy).2)

end PaperCheck

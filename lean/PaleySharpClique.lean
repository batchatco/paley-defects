import PaleySharpCharacter

/-! Theorem 6, equation (12), using ordinary square differences. -/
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

open scoped Pointwise

theorem sharp_clique (hb : (4*log 4)^(1/3:ℝ)/3 < b) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p ≠ 2 →
      ∀ A : Finset (ZMod p), (∀ x ∈ A, ∀ y ∈ A, x ≠ y → IsSquare (x-y)) →
      (A.card:ℝ) < (p:ℝ)^(1/3:ℝ)*exp (b*logRoot p) := by
  have hl := log_pos (show (1:ℝ) < 4 by norm_num)
  have hb' : 0 < b := lt_trans (by positivity) hb
  have hc : critical (1-2*(1/3)) < 3*b := by
    unfold critical
    rw [show 12*log 4*(1-2*(1/3)) = 4*log 4 by ring]
    linarith only [hb]
  obtain ⟨N,hN⟩ := scale_defect (le_refl (1/3:ℝ)) (by norm_num) hb'.le hc
    (Or.inr le_rfl) (by decide : 1 ≤ 2)
  refine ⟨N,?_⟩
  intro p hp hn h2 A ha
  by_contra! hm
  have hp' := hp.out.one_lt
  have ht : p ≤ 2*2*Nat.card (squares p) := by rw [squares_card h2]; omega
  have h := hN p hn A (-A) (squares p) (fun _ => 1) ht
    (by rw [squares_card h2]; omega) hm (by rwa [card_neg])
  have hz : defect A (-A) (squares p) (fun _ => 1) = 0 := by
    classical
    apply sum_eq_zero
    intro x hx
    rw [rowCount,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hv,hne,hout⟩ := mem_filter.mp hv
    apply hout
    apply (same_coset 1 hne).mpr
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hv
    have hh := ha x hx y hy (fun he => hne (by rw [he,add_neg_cancel]))
    rw [Units.val_one,map_one]
    apply (quadraticChar_one_iff_isSquare hne).mpr
    simpa only [sub_eq_add_neg] using hh
  rw [hz,Nat.cast_zero,card_neg] at h
  have hpos : (0:ℝ) < A.card := lt_of_lt_of_le (by positivity) hm
  exact h.not_gt (by positivity)

theorem coefficient_clique : (4*log 4)^(1/3:ℝ)/3 < 595/1000 := by
  have h := log_pos (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 3),show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,
    rpow_inv_lt_iff_of_pos (by positivity) (by norm_num) (by norm_num),
    rpow_natCast,show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  linarith only [log_two_interval.2]

end
end Paley.Raise

import PaleyAdaptiveSchedule

/-! Transfer a linear lower bound on the number of exceptions from
one column count to all larger column counts. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

variable {m C : ℕ}

theorem extend_sum {α : Type*} (f : α → ℕ) (hn : 0 < n)
    (h : ∀ B : Finset α, B.card = n → m*B.card ≤ ∑ b ∈ B, f b)
    (B : Finset α) (hb : n ≤ B.card) : m*B.card ≤ ∑ b ∈ B, f b := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases he : n = B.card
    · exact h B he.symm
    obtain ⟨b,hb',hmax⟩ := exists_max_image B f (card_pos.mp (by omega))
    have hs := ih _ (erase_ssubset hb') (by rw [card_erase_of_mem hb']; omega)
    have hm : m ≤ f b := by
      have ht := sum_le_card_nsmul (B.erase b) f (f b)
        (fun a ha => hmax a (mem_of_mem_erase ha))
      rw [smul_eq_mul,mul_comm] at ht
      exact Nat.le_of_mul_le_mul_right (hs.trans ht) (by rw [card_erase_of_mem hb']; omega)
    rw [← sum_erase_add _ f hb']
    have hc : B.card = (B.erase b).card+1 := by rw [card_erase_of_mem hb']; omega
    calc
      m*B.card = m*((B.erase b).card+1) := congrArg (m*·) hc
      _ ≤ _ := by rw [mul_add,mul_one]; exact Nat.add_le_add hs hm

theorem extend_defect (A : Finset (ZMod p)) (G : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (hn : 0 < n)
    (h : ∀ B : Finset (ZMod p), B.card = n → A.card*B.card ≤ C*defect A B G c)
    (B : Finset (ZMod p)) (hb : n ≤ B.card) :
    A.card*B.card ≤ C*defect A B G c := by
  classical
  let f := fun b => C*∑ a ∈ A,
    if a+b ≠ 0 ∧ ¬ ∃ x : G, a+b = ↑(c a * x.val) then (1:ℕ) else 0
  have ha (S : Finset (ZMod p)) : C*defect A S G c = ∑ b ∈ S, f b := by
    unfold f defect rowCount exceptions
    rw [← mul_sum,sum_comm]
    simp only [sum_boole,Nat.cast_id]
  rw [ha]
  exact extend_sum f hn (fun S hS => (h S hS).trans_eq (ha S)) B hb

end
end Paley.Raise

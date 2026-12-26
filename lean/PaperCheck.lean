import PaleyQuadratic
import Mathlib.Tactic.FieldSimp

/-! The two manuscript equations over the rationals. Both statements expand
the counts and sums so that comparison with the paper needs no local definitions. -/
open Finset
open scoped Classical
namespace PaperCheck
variable {p J e : ℕ} [Fact p.Prime]
theorem printed_one (A B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (hh : H ≠ ⊤) (hn : B.Nonempty)
    (he : 0 < e) (hb : B.card ≤ J) (ht : 100*J ≤ Nat.card H)
    (hw : 600*e*J ≤ B.card^2) :
    (e : ℚ)/2 * ((A.card : ℚ) - 2*Nat.card H/J - 4 - 4*J/e) ≤
      ((∑ a ∈ A, (B.filter fun b => a+b ≠ 0 ∧
          ¬ ∃ h : H, a+b = ↑(c a * h.val)).card : ℕ) : ℚ) := by
  change _ ≤ (Paley.defect A B H c : ℚ)
  have hj := (card_pos.mpr hn).trans_le hb
  have h := Paley.theorem_one A B H c hh hn he hb ht hw
  have hq : (A.card : ℚ)*e*J ≤ 2*J*Paley.defect A B H c +
      2*Nat.card H*e + 4*e*J + 4*(J : ℚ)^2 := by exact_mod_cast h
  field_simp
  linarith only [hq]

theorem printed_18 (hp : p ≠ 2) (A U : Finset (ZMod p))
    (hm : 8 ≤ A.card) (hs : U ⊆ A) (hb : A.card ≤ J)
    (ht : 100*J ≤ (p-1)/2) (hj : 4*((p-1)/2) ≤ A.card*J) :
    ((A.card : ℚ)-8)*U.card^2/(1200*J) - A.card/2 - 4*J ≤
      (A.card : ℚ)*U.card -
        ∑ i ∈ A, |∑ j ∈ U, (quadraticChar (ZMod p) (i-j) : ℚ)| := by
  have hpos : 0 < J := by omega
  have h := Paley.equation18 hp A U hm hs hb ht hj
  unfold Paley.diffGap at h
  have hq := (Int.cast_le (R := ℚ)).mpr h
  push_cast at hq
  field_simp
  linarith only [hq]
end PaperCheck

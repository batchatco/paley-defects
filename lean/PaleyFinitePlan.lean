import PaleyFiniteBudget

/-! Finite schedules for the proof in Section 8. The constructors contain
only numerical conditions. In particular every eligible smaller cutoff is
covered and the interpolation case does not require an enlargement. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

def boosted (k r h : ℕ) (a : ℝ) :=
  (a ^ (k : ℝ)⁻¹ + ((r : ℝ) * (h : ℝ)^(k-1)) ^ (k : ℝ)⁻¹)^k

inductive Plan (p n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℝ → Prop
  | base {s E k R : ℕ} {a : ℝ} (ha : 0 < a) (finish : R ≤ n) :
      Plan p n s E k R a
  | relax {s E k R : ℕ} {a b : ℝ} (le : b ≤ a) (next : Plan p n s E k R b) :
      Plan p n s E k R a
  | enlarge {s E k R r h : ℕ} {a : ℝ}
      (hk : 1 ≤ k) (hr : 0 < r) (hh : 0 < h) (ha : 0 < a)
      (hs : R+r+(k-1)*h ≤ s) (hp : s+h < p)
      (next : Plan p n (s+h) (E+h) k (R+r+(k-1)*h) (boosted k r h a)) :
      Plan p n s E k R a
  | descend {s E k R P L N M A : ℕ} {a β : ℝ}
      (w : Window p n s E k R P L N M A)
      (hb : 0 ≤ β)
      (saving : chargeAt n k E R P L M A β < (↑(P+1 : ℕ) : ℝ) * a)
      (next : ∀ j, n < j → j ≤ M → Plan p n s E (k-1) j (β*j)) :
      Plan p n s E k R a

variable {s E R : ℕ} {a : ℝ}

theorem Plan.sound (B : Finset (ZMod p)) (h : Plan p B.card s E k R a) :
    (muDim B s E k R : ℝ) < a := by
  induction h with
  | base ha finish => rw [base_case B finish,Nat.cast_zero]; exact ha
  | relax le _ ih => exact ih.trans_le le
  | @enlarge s E k R r h a hk hr hh ha hs hp _ ih =>
    by_contra! hn
    have hl := enlargement B hk hr hh hs hp ha hn
    have he := pow_le_pow_left₀ (by positivity) hl k
    rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega : k ≠ 0)] at he
    exact ih.not_ge he
  | descend w hb saving _ ih =>
    have h := (budget B w hb ih).trans_lt saving
    exact lt_of_mul_lt_mul_left h (Nat.cast_nonneg _)

omit [Fact p.Prime] in
theorem Plan.via_box (n r h : ℕ) (hk : 1 ≤ k) (hr : 0 < r) (hh : 0 < h)
    (ha : 0 < a) (hs : R+r+(k-1)*h ≤ s) (hp : s+h < p) {b : ℝ}
    (hb : b ≤ boosted k r h a)
    (next : Plan p n (s+h) (E+h) k (R+r+(k-1)*h) b) :
    Plan p n s E k R a :=
  .enlarge hk hr hh ha hs hp (.relax hb next)

end
end Paley.Raise

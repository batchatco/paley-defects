import PaleyRaisePivots

/-! Equation (14) for the same matrix nullities as (13). In dimension
j the box lengths are r in the first coordinate and h in each of the
other j−1 coordinates. The initial lower bound must be positive. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

theorem enlargement (B : Finset (ZMod p)) {j r : ℕ} (hj : 1 ≤ j)
    (hr : 0 < r) (hh : 0 < h) (hs : R+r+(j-1)*h ≤ s) (hp : s+h < p)
    {a : ℝ} (ha : 0 < a) (hl : a ≤ muDim B s E j R) :
    a ^ (j : ℝ)⁻¹ + ((r : ℝ) * (h : ℝ)^(j-1)) ^ (j : ℝ)⁻¹ ≤
      (muDim B (s+h) (E+h) j (R+r+(j-1)*h) : ℝ) ^ (j : ℝ)⁻¹ := by
  obtain ⟨m,rfl⟩ : ∃ m, j = m+1 := ⟨j-1,by omega⟩
  rw [← pivot_card] at hl ⊢
  exact Paley.Box.enlargement_count hr hh ha hl (card_le_card (expand_pivots hs hp))

/-- In the paper s = p − t + E − 1 and the new upper index is s+h.
The stronger bound above also allows equality of the new cutoff and s. -/
theorem equation14 (B : Finset (ZMod p)) {j r : ℕ} (hj : 1 ≤ j)
    (hr : 0 < r) (hh : 0 < h) (hs : R+r+(j-1)*h < s)
    (hp : s+h+(R+r+(j-1)*h) < p) {δ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hE : 0 < E)
    (hl : δ * R * (E : ℝ)^(j-1) ≤ muDim B s E j R) :
    (δ * R * (E : ℝ)^(j-1)) ^ (j : ℝ)⁻¹ +
      ((r : ℝ) * (h : ℝ)^(j-1)) ^ (j : ℝ)⁻¹ ≤
      (muDim B (s+h) (E+h) j (R+r+(j-1)*h) : ℝ) ^ (j : ℝ)⁻¹ :=
  enlargement B hj hr hh hs.le (by omega) (by positivity) hl

end
end Paley.Raise

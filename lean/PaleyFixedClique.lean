import PaleyFixedSchedule

/-! An explicit obstruction for cliques on a geometric scale. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

variable {A : Finset (ZMod p)} {y K q : ℕ}

theorem clique_cost (hp : p ≠ 2)
    (h : Schedule p A.card ((p-1)/2) d e J (2*d*e))
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    A.card*e*J ≤ d*((p-1)/2)*e + 2*d*e*J + d^2*J^2 := by
  have hs : sliceCount A (fun _ => 0) d e J ≤ sliceCost ((p-1)/2) d e J := by
    simpa [sliceCount] using clique_obstruction hp h hc
  simpa [gapBound] using gap_of_slice A _ h.pos hs

omit [Fact p.Prime] in
theorem cost_contradiction (hd : 1 ≤ d) (he : 0 < e) (hy : 0 < y)
    (hk : 256*d^2 ≤ K) (hn : n = 256*K*d*y)
    (hp : p ≤ y*(y*e))
    (hc : n*e*(y*e) ≤ d*((p-1)/2)*e + 2*d*e*(y*e) + d^2*(y*e)^2) : False := by
  have h1 : (p-1)/2 ≤ y*(y*e) := by omega
  have h2 : d+2*d+d^2 < 256*K*d := by
    have := Nat.le_mul_of_pos_right (256*K) hd
    nlinarith
  have h3 := Nat.mul_le_mul_right e (Nat.mul_le_mul_left d h1)
  have h4 := Nat.mul_le_mul_left (2*d*y*e^2) (show 1 ≤ y from hy)
  have h5 := Nat.mul_lt_mul_of_pos_right h2 (show 0 < y^2*e^2 by positivity)
  rw [hn] at hc
  linarith only [hc,h3,h4,h5]

theorem clique_scale (hp : p ≠ 2) (hd : 1 ≤ d) (hq : 2 ≤ q)
    (hu : p ≤ q^d*(q^d*q^(d-1)))
    (hw : factor d ≤ q^d) (hl : 16*factor d*(q^d*q^(d-1)) < p)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    A.card < 256*factor d*d*q^d := by
  by_contra! h
  obtain ⟨B,hb,hn⟩ := Finset.exists_subset_card_eq h
  have hs := power_schedule hd hq rfl rfl rfl hn hw hl
  have hx := clique_cost hp hs (fun a ha b hb' => hc a (hb ha) b (hb hb'))
  exact cost_contradiction hd (by positivity) (by positivity) factor_lower hn hu hx

end
end Paley.Raise

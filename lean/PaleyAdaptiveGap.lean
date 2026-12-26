import PaleyAdaptiveAverage

/-! A quantitative gap for every row-wise choice of cosets. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

variable {H y m K D : ℕ}

theorem cube_cost (hd : 1 ≤ d) (hK : 256*d^2 ≤ K) (hm : 2048*K*y ≤ m)
    (hy : 0 < y) (hu : t ≤ y^3)
    (hc : m*y*(y*y) ≤ d*(y*y)*D + d*t*y + 2*d*y*(y*y) + d^2*(y*y)^2) :
    m*y ≤ 2*d*D := by
  have ha : 2*(d+2*d+d^2) ≤ 2048*K := by nlinarith
  have hb := Nat.mul_le_mul_right (y^3) ((Nat.mul_le_mul_right y ha).trans hm)
  have ht := Nat.mul_le_mul_left (d*y) hu
  have hh := Nat.mul_le_mul_left (2*d*y^3) (show 1 ≤ y from hy)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < y^2 by positivity)
  linarith only [hc,hb,ht,hh]

def gapFactor (H : ℕ) := 2*layers H*overhead H

theorem overhead_pos (H : ℕ) : 0 < overhead H := by
  have h := reserve_lower H
  have := layers_pos H
  have h' := overhead_lower H
  nlinarith

theorem cube_defect (A B : Finset (ZMod p)) (G : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (hH : 1 ≤ H)
    (hy : 128*reserve H < y) (hu : y ≤ 2^(64*H^3))
    (hm : overhead H*y ≤ A.card) (hn : overhead H*y ≤ B.card)
    (ht : 2*Nat.card G ≤ p) (hp : 4*reserve H*(y*y) < Nat.card G)
    (hl : Nat.card G ≤ y^3) :
    A.card*B.card ≤ gapFactor H*defect A B G c := by
  have hy0 : 0 < y := by omega
  refine extend_defect A G c (Nat.mul_pos (overhead_pos H) hy0) ?_ B hn
  intro S hs
  have w := cube_schedule hH hy hu hs.ge ht hp
  have h := cube_cost (layers_pos H) (reserve_lower H)
    ((Nat.mul_le_mul_right y (overhead_lower H)).trans hm) hy0 hl (w.gap A c)
  rw [hs,gapFactor]
  linarith only [Nat.mul_le_mul_right (overhead H) h]

end
end Paley.Raise

import PaleyFixedClique

/-! A bound with exponent d/(3d−1) for every d ≥ 1 and every odd prime.
The constant depends only on d. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}

theorem ceiling_scale {a : ℕ} (hp : 1 < p) (ha : 0 < a) :
    ∃ q : ℕ, 2 ≤ q ∧ p ≤ q^a ∧ q^a < 2^a*p := by
  have hx : ∃ q : ℕ, p ≤ q^a := ⟨p,Nat.le_self_pow ha.ne' p⟩
  let q := Nat.find hx
  have hu : p ≤ q^a := Nat.find_spec hx
  have hq : 2 ≤ q := by
    by_contra! h
    have := Nat.pow_le_pow_left (show q ≤ 1 by omega) a
    rw [one_pow] at this
    omega
  have hl : (q-1)^a < p := lt_of_not_ge (Nat.find_min hx (show q-1 < q by omega))
  refine ⟨q,hq,hu,(Nat.pow_le_pow_left (show q ≤ 2*(q-1) by omega) a).trans_lt ?_⟩
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_left hl (by positivity)

def scaleFactor (d : ℕ) := (16*factor d*2^(3*d-1))^2

theorem scale_large (hd : 1 ≤ d) : 256*factor d*d ≤ scaleFactor d := by
  have h : 256*d^2 ≤ factor d := factor_lower
  have hk : d ≤ factor d := by nlinarith
  have hb := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right (16*factor d)
    (show 0 < 2^(3*d-1) by positivity)) 2
  exact le_trans (by nlinarith [Nat.mul_le_mul_left (256*factor d) hk]) hb

theorem scale_high {a y v : ℕ} (h : 16*K*2^a < y)
    (hl : y*v < 2^a*p) (hv : 0 < v) : K ≤ y ∧ 16*K*v < p := by
  have hk : 16*K ≤ 16*K*2^a := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨by omega, Nat.lt_of_mul_lt_mul_left (a := 2^a) ?_⟩
  have := Nat.mul_lt_mul_of_pos_right h hv
  linarith only [this,hl]


variable [Fact p.Prime] {A : Finset (ZMod p)}

theorem scale_bound (hp : p ≠ 2) (hd : 1 ≤ d) (hq : 2 ≤ q)
    (hu : p ≤ q^(3*d-1)) (hl : q^(3*d-1) < 2^(3*d-1)*p)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    A.card ≤ scaleFactor d*q^d := by
  have he : q^(3*d-1) = q^d*(q^d*q^(d-1)) := by
    rw [← pow_add,← pow_add,show d+(d+(d-1)) = 3*d-1 by omega]
  rw [he] at hu hl
  by_cases h : 16*factor d*2^(3*d-1) < q^d
  · obtain ⟨hw,hv⟩ := scale_high h hl (by positivity)
    exact (clique_scale hp hd hq hu hw hv hc).le.trans
      (Nat.mul_le_mul_right _ (scale_large hd))
  have ha : A.card ≤ p := by simpa [ZMod.card] using A.card_le_univ
  have hb := Nat.pow_le_pow_right (by omega : 0 < q) (Nat.sub_le d 1)
  calc
    _ ≤ q^d*(q^d*q^(d-1)) := ha.trans hu
    _ ≤ q^d*(q^d*q^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
    _ = (q^d)^2*q^d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_not_gt h) 2)

/-- Cleared form of the fixed-dimension clique estimate. -/
theorem clique_power (hp : p ≠ 2) (hd : 1 ≤ d)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    A.card^(3*d-1) ≤ (scaleFactor d*2^d)^(3*d-1)*p^d := by
  obtain ⟨q,hq,hu,hl⟩ := ceiling_scale (Fact.out : p.Prime).one_lt
    (show 0 < 3*d-1 by omega)
  have h := Nat.pow_le_pow_left (scale_bound hp hd hq hu hl hc) (3*d-1)
  refine h.trans ?_
  rw [mul_pow,mul_pow,mul_assoc (scaleFactor d ^ (3*d-1))]
  have hh := Nat.pow_le_pow_left hl.le d
  rw [← pow_mul,mul_comm (3*d-1) d,pow_mul,mul_pow,← pow_mul 2,mul_comm (3*d-1) d,pow_mul] at hh
  exact Nat.mul_le_mul_left _ hh

end
end Paley.Raise

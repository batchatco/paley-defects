import PaleyUnequalChoice

/-! An explicit version of the subgroup defect theorem on unequal sets. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}

variable {m F : ℕ}

theorem uneq_length (hH : 1 ≤ H) (hm : 0 < m)
    (ht : t ≤ m*n*2^(48*H^3)) (hj : m*J ≤ 9*layers H*t) :
    3*J ≤ n*(2^(16*H))^rounds H := by
  have h1 : 27*layers H ≤ 2^(16*H^3) := by
    have h2 := layers_upper hH
    calc
      _ ≤ 2^5*2^(2*H+1) := Nat.mul_le_mul (by decide) h2
      _ ≤ _ := by
        rw [← pow_add]
        have := Nat.le_self_pow (by decide : 3 ≠ 0) H
        exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← pow_mul,show 16*H*rounds H = 48*H^3+16*H^3 by unfold rounds; ring,pow_add]
  apply Nat.le_of_mul_le_mul_left _ hm
  linarith only [hj,Nat.mul_le_mul h1 ht]

theorem uneq_cost
    (he : n ≤ 2*F*e) (hj : 8*d*t ≤ m*J) (hp : 0 < J)
    (hm : 16*d ≤ m) (hc : 4*d^2*J ≤ m*e)
    (hg : m*e*J ≤ d*J*D + d*t*e + 2*d*e*J + d^2*J^2) :
    m*n ≤ 128*d^3*F*D := by
  have hh : m*e ≤ 2*d*D := by
    apply Nat.le_of_mul_le_mul_right _ hp
    linarith only [hg,Nat.mul_le_mul_right e hj,Nat.mul_le_mul_right (e*J) hm,
      Nat.mul_le_mul_right J hc]
  have hb : 4*d ≤ 128*d^3 := by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) d
    omega
  linarith only [Nat.mul_le_mul_left m he,Nat.mul_le_mul_left (2*F) hh,
    Nat.mul_le_mul_right (F*D) hb]

variable [Fact p.Prime]

theorem unequal_defect (A B : Finset (ZMod p)) (G : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (hH : 1 ≤ H) (hm : 0 < A.card)
    (hn : overhead H ≤ B.card) (ht : A.card*B.card ≤ Nat.card G)
    (hu : Nat.card G ≤ A.card*B.card*2^(48*H^3)) (hp : 2*Nat.card G ≤ p)
    (ha : expense H*Nat.card G ≤ A.card^2*B.card) :
    A.card*B.card ≤ expense H*defect A B G c := by
  have h0 := (overhead_pos H).trans_le hn
  obtain ⟨e,he,he1,he2⟩ := width_choice (overhead_pos H) hn
  obtain ⟨J,hj,hj'⟩ := pole_choice hm ((Nat.le_mul_of_pos_right _ h0).trans ht) (layers_pos H)
  obtain ⟨hw,hs,hr,hm',hc⟩ := uneq_bounds (layers_pos H) (reserve_lower H)
    (overhead_lower H) hm h0 ht ha he1 he2 hj hj'
  have hE : H ≤ 2*layers H*e :=
    (layers_lower H).trans ((show layers H ≤ 2*layers H by omega).trans
      (Nat.le_mul_of_pos_right _ he))
  have w := plan_schedule (i := rounds H) hH he hE le_rfl
    (show 0 < 2^(16*H) by positivity) (adaptive_room hH he1) hp hw le_rfl
    hs hr (uneq_length hH hm hu hj')
  exact uneq_cost he2 hj w.order hm' hc (w.gap A c)

end
end Paley.Raise

import PaleyAdaptiveConstants

/-! A uniform penalty for all sufficiently large column and row sets. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

variable {H y : ℕ}

omit [Fact p.Prime] in
theorem root_room (hH : 1 ≤ H) (hu : p ≤ 2^(192*H^3)) (hy : 2 ≤ y)
    (hp : p ≤ y^3) (hmin : (y-1)^3 < p) (hl : y^3 < 2^3*p) (hn : penalty H*y ≤ p) :
    128*reserve H < y ∧ y ≤ 2^(64*H^3) ∧ 4*reserve H*(y*y) < (p-1)/2 := by
  have h1 : penalty H ≤ y^2 := by
    rw [show (3:ℕ) = 2+1 by rfl,pow_succ] at hp
    exact Nat.le_of_mul_le_mul_right (hn.trans hp) (by omega)
  have h2 := (penalty_bounds hH).2.2.trans_le h1
  have h3 : 128*reserve H < y := by
    by_contra! hx
    exact h2.not_ge (Nat.pow_le_pow_left hx _)
  refine ⟨h3,?_,?_⟩
  · by_contra! hx
    have hh := Nat.pow_le_pow_left (show 2^(64*H^3) ≤ y-1 by omega) 3
    have ht : p ≤ (2^(64*H^3))^3 := by
      rw [← pow_mul,show 64*H^3*3 = 192*H^3 by ring]
      exact hu
    exact hmin.not_ge (ht.trans hh)
  · have h4 := Nat.mul_lt_mul_of_pos_right h3 (show 0 < y*y by positivity)
    have hpos : 0 < reserve H := by
      have := reserve_lower H
      have := layers_pos H
      nlinarith
    have hh : 0 < reserve H*y*y := Nat.mul_pos (Nat.mul_pos hpos (by omega)) (by omega)
    have hx : 2*(4*reserve H*(y*y)+1) < p := by linarith only [h4,hl,hh]
    omega


def cubeSize (H p : ℕ) := (2*penalty H)^3*p

omit [Fact p.Prime] in
theorem select_cube (hp : 1 < p) :
    ∃ y : ℕ, 2 ≤ y ∧ p ≤ y^3 ∧ (y-1)^3 < p ∧ y^3 < 2^3*p := by
  have hx : ∃ q : ℕ, p ≤ q^3 := ⟨p,Nat.le_self_pow (by decide) _⟩
  let y := Nat.find hx
  have hu : p ≤ y^3 := Nat.find_spec hx
  have hy : 2 ≤ y := by
    by_contra! h
    have := Nat.pow_le_pow_left (show y ≤ 1 by omega) 3
    rw [one_pow] at this
    omega
  have hl : (y-1)^3 < p := lt_of_not_ge (Nat.find_min hx (show y-1 < y by omega))
  refine ⟨y,hy,hu,hl,(Nat.pow_le_pow_left (show y ≤ 2*(y-1) by omega) 3).trans_lt ?_⟩
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_left hl (by positivity)

omit [Fact p.Prime] in
theorem cube_trim {m : ℕ} (hl : y^3 < 2^3*p) (hm : cubeSize H p ≤ m^3) :
    penalty H*y ≤ m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  unfold cubeSize at hm
  rw [mul_pow] at hm ⊢
  linarith only [hm,Nat.mul_le_mul_left (penalty H^3) hl.le]

theorem cube_squares (hp : p ≠ 2) (hH : 1 ≤ H) (hu : p ≤ 2^(192*H^3))
    (A B : Finset (ZMod p)) (hm : cubeSize H p ≤ A.card^3) (hn : cubeSize H p ≤ B.card^3)
    (c : ZMod p → (ZMod p)ˣ) :
    A.card*B.card ≤ penalty H * defect A B (squares p) c := by
  obtain ⟨y,hy,hp',hmin,hl⟩ := select_cube (Fact.out : p.Prime).one_lt
  have ha : B.card ≤ p := by simpa [ZMod.card] using card_le_univ B
  obtain ⟨hw,hy',ht⟩ := root_room hH hu hy hp' hmin hl ((cube_trim hl hn).trans ha)
  obtain ⟨hf,hg,_⟩ := penalty_bounds hH
  have he := Nat.mul_le_mul_right y hf
  exact (cube_defect A B (squares p) c hH hw hy' (he.trans (cube_trim hl hm))
    (he.trans (cube_trim hl hn)) (by rw [squares_card hp]; omega)
    (by rw [squares_card hp]; exact ht) (by rw [squares_card hp]; omega)).trans
      (Nat.mul_le_mul_right _ hg)


theorem cube_quadratic (hp : p ≠ 2) (hH : 1 ≤ H) (hu : p ≤ 2^(192*H^3))
    (A B : Finset (ZMod p)) (hm : cubeSize H p ≤ A.card^3) (hn : cubeSize H p ≤ B.card^3) :
    (2 : ℤ)*A.card*B.card ≤ (penalty H : ℤ)*qgap A B := by
  obtain ⟨c,hc⟩ := quadratic_exact hp A B
  rw [hc]
  have hh := Int.ofNat_le.mpr (cube_squares hp hH hu A B hm hn c)
  push_cast at hh
  have hz : (0 : ℤ) ≤ (penalty H : ℤ) *
      (∑ a ∈ A, ∑ b ∈ B, if a+b = 0 then (1 : ℤ) else 0) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> decide)
  linarith only [hh,hz]

open scoped Pointwise

theorem cube_clique (hp : p ≠ 2) (hH : 1 ≤ H) (hu : p ≤ 2^(192*H^3))
    (A : Finset (ZMod p))
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    A.card^3 < cubeSize H p := by
  classical
  by_contra! hm
  have h := cube_squares hp hH hu A (-A) hm (by rwa [card_neg]) (fun _ => 1)
  have hz : defect A (-A) (squares p) (fun _ => 1) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [rowCount,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hv,hne,hout⟩ := mem_filter.mp hv
    apply hout
    apply (same_coset 1 hne).mpr
    obtain ⟨b,hb,rfl⟩ := mem_neg.mp hv
    have hh := hc a ha b hb (fun he => hne (by rw [he,add_neg_cancel]))
    simpa [sub_eq_add_neg] using hh
  rw [card_neg,hz,mul_zero] at h
  have hp' := (Fact.out : p.Prime).pos
  have ht : 0 < cubeSize H p := by unfold cubeSize penalty; positivity
  have ha : 0 < A.card := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh] at hm
    exact (ht.trans_le hm).false
  exact (Nat.mul_pos ha ha).not_ge h

end
end Paley.Raise

import PaleyFinitePlan
import PaleyQuadratic

/-! From a numerical schedule to (4), (5), quadratic deficit and a
Paley clique obstruction, with no unproved separation hypothesis. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

open scoped Pointwise
variable {A B : Finset (ZMod p)} {H : Subgroup (ZMod p)ˣ} {E n : ℕ}

structure Schedule (p n t d e J E : ℕ) : Prop where
  dim : 1 ≤ d
  pos : 0 < e
  labels : e ≤ n
  order : 0 < J
  group : t ≤ p
  grow : e ≤ E
  room : E ≤ t
  cutoff : 2*J+d*E ≤ p-t
  plan : Plan p n (p-t+(E-1)) E d (2*J+d*E)
    ((↑((J+d+(E-e)+1)*(E-e+1)^(d-1) : ℕ) : ℝ) - ↑(E^d : ℕ))

omit [Fact p.Prime] in
theorem schedule_of_fraction (hd : 1 ≤ d) (he : 0 < e) (hn : e ≤ n)
    (hj : 0 < J) (ht : t ≤ p) (hl : e ≤ E) (hu : E ≤ t)
    (hR : 2*J+d*E ≤ p-t) (hs : 2*d*e ≤ E) (hj' : 8*E ≤ J) (hr : d*E ≤ J)
    {θ : ℝ} (hθ : θ ≤ 1/8)
    (plan : Plan p n (p-t+(E-1)) E d (2*J+d*E)
      (θ * (↑(2*J+d*E : ℕ) : ℝ) * (E : ℝ)^(d-1))) :
    Schedule p n t d e J E := by
  refine ⟨hd,he,hn,hj,ht,hl,hu,hR,.relax ?_ plan⟩
  let u := (J+d+(E-e)+1)*(E-e+1)^(d-1) - E^d
  have hb : J*(E-e+1)^(d-1) ≤ u + E^d := by
    have := Nat.mul_le_mul_right ((E-e+1)^(d-1)) (show J ≤ J+d+(E-e)+1 by omega)
    unfold u; omega
  have h := initial_fraction hd (he.trans_le hl) hs hj' hr hb
  have hpos : 0 < (2*J+d*E)*E^(d-1) := by have := he.trans_le hl; positivity
  have hh : (↑(2*J+d*E : ℕ) : ℝ)*(E : ℝ)^(d-1) ≤ 8 * (u : ℝ) := by exact_mod_cast h
  have hu' : E^d ≤ (J+d+(E-e)+1)*(E-e+1)^(d-1) := by unfold u at h; omega
  unfold u at hh
  rw [Nat.cast_sub hu'] at hh
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right hθ (by positivity)).trans ?_
  linarith only [hh]

theorem Schedule.exclude (h : Schedule p B.card t d e J E) :
    ¬ GridAgreement B t e J d := by
  intro ha
  have hh := initial_bound h.dim ha h.group h.pos h.grow h.room h.cutoff
  have hl := h.plan.sound B
  apply hl.not_ge
  rw [sub_le_iff_le_add,← Nat.cast_add]
  exact Nat.cast_le.mpr hh

theorem Schedule.slice (h : Schedule p B.card (Nat.card H) d e J E)
    (A : Finset (ZMod p)) (c : ZMod p → (ZMod p)ˣ) :
    sliceCount A (rowCount B H c) d e J ≤ sliceCost (Nat.card H) d e J :=
  slice_of_no_agreement h.labels h.order (by have := h.cutoff; omega) h.exclude

theorem Schedule.gap (h : Schedule p B.card (Nat.card H) d e J E)
    (A : Finset (ZMod p)) (c : ZMod p → (ZMod p)ˣ) :
    A.card*e*J ≤ d*J*defect A B H c + d*Nat.card H*e + 2*d*e*J + d^2*J^2 :=
  gap_of_slice A _ h.pos (h.slice A c)

theorem quadratic_gap (hp : p ≠ 2) (h : Schedule p B.card ((p-1)/2) d e J E)
    (A : Finset (ZMod p)) :
    (2 : ℤ)*↑(A.card*e*J : ℕ) ≤ ↑(d*J : ℕ)*qgap A B +
      2*↑(d*((p-1)/2)*e + 2*d*e*J + d^2*J^2 : ℕ) := by
  obtain ⟨c,hc⟩ := quadratic_exact hp A B
  rw [hc,← squares_card hp]
  rw [← squares_card hp] at h
  have hg := h.gap A c
  have hh := (Int.ofNat_le.mpr hg)
  push_cast at hh ⊢
  have hn : (0 : ℤ) ≤ (d : ℤ)*J * (∑ a ∈ A, ∑ b ∈ B, if a+b = 0 then (1 : ℤ) else 0) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> decide)
  linarith only [hn,hh]

theorem clique_obstruction (hp : p ≠ 2)
    (h : Schedule p A.card ((p-1)/2) d e J E)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    J*(A.card*e^d) ≤ sliceCost ((p-1)/2) d e J := by
  classical
  rw [← squares_card hp] at h ⊢
  have hb : Schedule p (-A).card (Nat.card (squares p)) d e J E := by
    rw [card_neg]; exact h
  have hz (a) (ha : a ∈ A) : rowCount (-A) (squares p) (fun _ => 1) a = 0 := by
    rw [rowCount,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hv,hne,hout⟩ := mem_filter.mp hv
    apply hout
    apply (same_coset 1 hne).mpr
    obtain ⟨b,hb,rfl⟩ := mem_neg.mp hv
    have hh := hc a ha b hb (fun he => hne (by rw [he,add_neg_cancel]))
    simpa [sub_eq_add_neg] using hh
  have hh := hb.slice A (fun _ => 1)
  unfold sliceCount at hh
  rw [sum_congr rfl (g := fun _ => e^d) (fun a ha => by rw [hz a ha,Nat.sub_zero]),
    sum_const,smul_eq_mul] at hh
  exact hh

end
end Paley.Raise

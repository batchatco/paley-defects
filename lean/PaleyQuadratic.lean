import PaleyTheoremOne
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! The exact quadratic deficit in Section 2 and its finite estimates. -/
namespace Paley
open Finset
variable {p J e : ℕ} [Fact p.Prime]

noncomputable def squares (p : ℕ) [Fact p.Prime] : Subgroup (ZMod p)ˣ :=
  (quadraticChar (ZMod p)).toUnitHom.ker

theorem negative_unit (hp : p ≠ 2) :
    ∃ u : (ZMod p)ˣ, quadraticChar (ZMod p) u = -1 :=
  quadraticChar_exists_neg_one' (by rw [ZMod.ringChar_zmod_n]; exact hp)

theorem squares_proper (hp : p ≠ 2) : squares p ≠ ⊤ := by
  obtain ⟨u,hu⟩ := negative_unit hp
  intro h
  have hm : u ∈ squares p := h.symm ▸ Subgroup.mem_top _
  have he := congrArg (fun z : ℤˣ => z.val) (MonoidHom.mem_ker.mp hm)
  change quadraticChar (ZMod p) u = 1 at he
  omega

theorem squares_card (hp : p ≠ 2) : Nat.card (squares p) = (p-1)/2 := by
  obtain ⟨u,hu⟩ := negative_unit hp
  let f := (quadraticChar (ZMod p)).toUnitHom
  have hr : (f.range : Set ℤˣ) = {1,-1} := by
    ext v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact fun _ => Int.units_eq_one_or v
    · rintro (rfl|rfl)
      · exact ⟨1,map_one f⟩
      · exact ⟨u,Units.ext hu⟩
  have hc : Nat.card f.range = 2 := by
    change Nat.card (↥(f.range : Set ℤˣ)) = 2
    rw [hr, Nat.card_coe_set_eq, Set.ncard_pair (by decide : (1 : ℤˣ) ≠ -1)]
  have ht := f.ker.index_mul_card
  rw [Subgroup.index_ker, hc, Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
    ZMod.card_units] at ht
  change Nat.card f.ker = _
  omega

theorem same_coset (u : (ZMod p)ˣ) {x : ZMod p} (hx : x ≠ 0) :
    (∃ h : squares p, x = ↑(u * h.val)) ↔
      quadraticChar (ZMod p) x = quadraticChar (ZMod p) u := by
  let f := (quadraticChar (ZMod p)).toUnitHom
  let v := Units.mk0 x hx
  change (∃ h : f.ker, x = ↑(u * h.val)) ↔ (f v).val = (f u).val
  constructor
  · rintro ⟨h,hh⟩
    have hv : v = u*h.val := Units.ext hh
    rw [hv,map_mul,MonoidHom.mem_ker.mp h.property,mul_one]
  · intro h
    have hmem : u⁻¹*v ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,Units.ext h,inv_mul_cancel]
    exact ⟨⟨_,hmem⟩, by simp [v]⟩

noncomputable def qsum (B : Finset (ZMod p)) (a : ZMod p) : ℤ :=
  ∑ b ∈ B, quadraticChar (ZMod p) (a+b)

theorem quadratic_row (B : Finset (ZMod p)) (c : ZMod p → (ZMod p)ˣ) (a : ZMod p) :
    quadraticChar (ZMod p) (c a) * qsum B a +
    2 * (rowCount B (squares p) c a : ℤ) +
    (∑ b ∈ B, if a+b = 0 then (1 : ℤ) else 0) = B.card := by
  classical
  unfold qsum rowCount exceptions
  rw [← sum_boole, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    show (B.card : ℤ) = ∑ _ ∈ B, (1 : ℤ) by simp]
  refine sum_congr rfl fun b _ => ?_
  by_cases hx : a+b = 0
  · simp [hx]
  simp only [hx, ne_eq, not_false_eq_true, true_and, same_coset _ hx, ite_false]
  rcases quadraticChar_dichotomy (c a).ne_zero with h|h <;>
    rcases quadraticChar_dichotomy hx with k|k <;> simp [h,k]

noncomputable def qgap (A B : Finset (ZMod p)) : ℤ :=
  (A.card : ℤ)*B.card - ∑ a ∈ A, |qsum B a|

/-- Corollary 3, quadratic case. The choice of a target depends on the row. -/
theorem quadratic_exact (hp : p ≠ 2) (A B : Finset (ZMod p)) :
    ∃ c, qgap A B = 2 * (defect A B (squares p) c : ℤ) +
      ∑ a ∈ A, ∑ b ∈ B, if a+b = 0 then (1 : ℤ) else 0 := by
  obtain ⟨u,hu⟩ := negative_unit hp
  let c : ZMod p → (ZMod p)ˣ := fun a => if qsum B a < 0 then u else 1
  refine ⟨c,?_⟩
  have h (a : ZMod p) : quadraticChar (ZMod p) (c a) * qsum B a = |qsum B a| := by
    unfold c
    split
    · rename_i ha
      rw [hu, neg_one_mul, abs_of_neg ha]
    · rename_i ha
      rw [Units.val_one, map_one, one_mul, abs_of_nonneg (le_of_not_gt ha)]
  have he := Finset.sum_congr (s₁ := A) rfl fun a _ => quadratic_row B c a
  simp only [h, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at he
  unfold qgap defect
  rw [Nat.cast_sum]
  linarith only [he]

theorem quadratic_estimate (hp : p ≠ 2) (A B : Finset (ZMod p)) (hn : B.Nonempty)
    (he : 0 < e) (hb : B.card ≤ J) (ht : 100*J ≤ (p-1)/2)
    (hw : 500*e*J ≤ B.card^2) :
    (A.card : ℤ)*e*J ≤ J*qgap A B + 2*(((p-1)/2 : ℕ) : ℤ)*e + 4*e*J + 4*(J : ℤ)^2 := by
  obtain ⟨c,hc⟩ := quadratic_exact hp A B
  rw [← squares_card hp] at ht ⊢
  have ha := explicit_wide A B (squares p) c (squares_proper hp) hn he hb ht hw
  have hd : 2 * (defect A B (squares p) c : ℤ) ≤ qgap A B := by
    rw [hc]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by split <;> decide)
  have hi := Int.ofNat_le.mpr ha
  push_cast at hi
  linarith only [hi,mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg J)]

/-- Finite version of the quadratic estimate, with a floor error. -/
theorem quadratic_floor (hp : p ≠ 2) (A B : Finset (ZMod p)) {d : ℕ}
    (hd : 500 ≤ d) (hm : 8 ≤ A.card) (hb : B.card ≤ J)
    (ht : 100*J ≤ (p-1)/2) (hj : 4*((p-1)/2) ≤ A.card*J) (hpos : 0 < J) :
    ((A.card : ℤ)-8)*(B.card : ℤ)^2 ≤
      2*d*J*qgap A B + (d : ℤ)*J*(A.card+8*(J : ℤ)) := by
  let e := B.card^2/(d*J)
  have hprod : 0 < d*J := Nat.mul_pos (by omega) hpos
  have hle : d*e*J ≤ B.card^2 := by
    rw [mul_right_comm]
    exact Nat.mul_div_le _ _
  have hlu : B.card^2 < d*J*(e+1) := Nat.lt_mul_div_succ _ hprod
  have hmain : (A.card : ℤ)*e*J ≤ J*qgap A B +
      2*(((p-1)/2 : ℕ) : ℤ)*e + 4*e*J + 4*(J : ℤ)^2 := by
    by_cases he : 0 < e
    · have hn : B.Nonempty := card_pos.mp (by
        by_contra! hz
        simp [e, Nat.eq_zero_of_le_zero hz] at he)
      exact quadratic_estimate hp A B hn he hb ht
        ((Nat.mul_le_mul_right J (Nat.mul_le_mul_right e hd)).trans hle)
    · obtain ⟨c,hc⟩ := quadratic_exact hp A B
      have hz : 0 ≤ qgap A B := by
        rw [hc]
        exact add_nonneg (by positivity) (sum_nonneg fun _ _ =>
          sum_nonneg fun _ _ => by split <;> decide)
      rw [show e = 0 from Nat.eq_zero_of_not_pos he]
      simp only [Nat.cast_zero,mul_zero,zero_mul]
      positivity
  have hm' : (0 : ℤ) ≤ A.card - 8 := by omega
  have hj' : 4*(((p-1)/2 : ℕ) : ℤ) ≤ (A.card : ℤ)*J := by exact_mod_cast hj
  have hl' : (B.card : ℤ)^2 ≤ (d : ℤ)*J*(e+1 : ℤ) := by exact_mod_cast hlu.le
  linarith only [mul_le_mul_of_nonneg_left hmain (Int.natCast_nonneg d),
    mul_le_mul_of_nonneg_left hj' (show (0 : ℤ) ≤ d*e by positivity),
    mul_le_mul_of_nonneg_left hl' hm', show (0 : ℤ) ≤ d*J by positivity]

noncomputable def diffGap (A U : Finset (ZMod p)) : ℤ :=
  (A.card : ℤ)*U.card - ∑ i ∈ A, |∑ j ∈ U, quadraticChar (ZMod p) (i-j)|

theorem diff_floor (hp : p ≠ 2) (A U : Finset (ZMod p)) {d : ℕ}
    (hd : 500 ≤ d) (hm : 8 ≤ A.card) (hs : U ⊆ A) (hb : A.card ≤ J)
    (ht : 100*J ≤ (p-1)/2) (hj : 4*((p-1)/2) ≤ A.card*J) (hpos : 0 < J) :
    ((A.card : ℤ)-8)*(U.card : ℤ)^2 ≤
      2*d*J*diffGap A U + (d : ℤ)*J*(A.card+8*(J : ℤ)) := by
  have h := quadratic_floor hp A (U.map (Equiv.neg _).toEmbedding) hd hm
    (by rw [card_map]; exact (card_le_card hs).trans hb) ht hj hpos
  simpa only [diffGap,qgap,qsum,card_map,sum_map,Equiv.toEmbedding_apply,
    Equiv.neg_apply,sub_eq_add_neg] using h

/-- Equation (18), multiplied by 1200J. -/
theorem equation18 (hp : p ≠ 2) (A U : Finset (ZMod p))
    (hm : 8 ≤ A.card) (hs : U ⊆ A) (hb : A.card ≤ J)
    (ht : 100*J ≤ (p-1)/2) (hj : 4*((p-1)/2) ≤ A.card*J) :
    ((A.card : ℤ)-8)*(U.card : ℤ)^2 ≤
      1200*J*diffGap A U + 600*(J : ℤ)*(A.card+8*(J : ℤ)) := by
  simpa using diff_floor hp A U (d := 600) (by decide) hm hs hb ht hj (by omega)

/-- Stronger version of (18), multiplied by 1000J. -/
theorem equation18_wide (hp : p ≠ 2) (A U : Finset (ZMod p))
    (hm : 8 ≤ A.card) (hs : U ⊆ A) (hb : A.card ≤ J)
    (ht : 100*J ≤ (p-1)/2) (hj : 4*((p-1)/2) ≤ A.card*J) :
    ((A.card : ℤ)-8)*(U.card : ℤ)^2 ≤
      1000*J*diffGap A U + 500*(J : ℤ)*(A.card+8*(J : ℤ)) := by
  simpa using diff_floor hp A U (d := 500) (by decide) hm hs hb ht hj (by omega)
end Paley

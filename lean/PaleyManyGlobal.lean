import PaleyManyConvert

/-! The cleared identity on B^d by degree and the product of local divisors. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

variable {A B : Finset (ZMod p)} {H : Subgroup (ZMod p)ˣ} {c : ZMod p → (ZMod p)ˣ}

theorem weight_degree (t J n : ℕ) (v : Fin d → ZMod p) :
    (weight t J n v).natDegree ≤ d*J := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  have hd := denom_degree (M := J) v a
  rw [Fintype.card_fin] at hd
  unfold diagonal
  split
  · exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hd)
  simp

theorem short_degree (t : ℕ) (w : Idx d J e → (ZMod p)[X]) (v : Fin d → ZMod p)
    {D : ℕ} (hw : ∀ u, (w u).natDegree ≤ D) :
    (shortValue t w v).natDegree ≤ D+d*J := by
  apply natDegree_sum_le_of_forall_le
  intro u _
  unfold basic generator mon
  apply natDegree_mul_le.trans
  apply Nat.add_le_add (hw u)
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact weight_degree _ _ _ _)

theorem box_degree (q : Tail d e → (ZMod p)[X]) (v : Fin d → ZMod p) {D : ℕ}
    (hq : ∀ i, (q i).natDegree ≤ D) : (boxSum q v).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  unfold mon
  exact natDegree_mul_le.trans (by rw [natDegree_C,add_zero]; exact hq i)

theorem nodes_degree (t : ℕ) (v : Fin d → ZMod p) :
    (nodes v ^ t).natDegree ≤ d*t := by
  have he : nodes v ^ t = denom v t 0 := by simp [nodes,denom,← prod_pow]
  rw [he]
  simpa only [Fintype.card_fin] using denom_degree (M := t) v 0

theorem many_global (q : Tail d e → (ZMod p)[X]) (w : Idx d J e → (ZMod p)[X])
    (h0 : d*(Nat.card H+J) < A.card*J)
    (hq : ∀ i, (q i).natDegree + d*(Nat.card H+J) < A.card*J)
    (hw : ∀ u, (w u).natDegree + d*J < A.card*J)
    (hl : ∀ a ∈ A, ∀ v : Fin d → ZMod p,
        (X-C a)^J ∣ shortValue (Nat.card H) w v -
        boxSum q v * (C (↑(c a) : ZMod p)^(d*Nat.card H) *
          ∑ j : Fin J, (X-C a)^j.val * weight (Nat.card H) J j.val v))
    (hz : ∀ a : A, ∀ v : Fin d → ZMod p, ∀ i, v i ∈ exceptions B H c a.val →
      (X-C a.val)^J ∣ boxSum q v)
    (hne : ∃ v, (∀ i, v i ∈ B) ∧ boxSum q v ≠ 0) :
    GridAgreement B (Nat.card H) e J d := by
  classical
  refine ⟨convertData w,boxSum q,box_image q,?_,hne⟩
  intro v hv
  rw [convert_value,mul_comm (nodes v ^ _)]
  let t := Nat.card H
  let D := nodes v ^ (t+J)
  let Y := shortValue t w v
  let f := boxSum q v * D - Y
  have hdiv (a) (ha : a ∈ A) : (X-C a)^J ∣ f := by
    let L := (C (↑(c a) : ZMod p))^(d*t) *
      ∑ j : Fin J, (X-C a)^j.val * weight t J j.val v
    have hd : (X-C a)^J ∣ boxSum q v * (D-L) := by
      by_cases hb : ∀ i, v i ∉ exceptions B H c a
      · exact dvd_mul_of_dvd_right (grid_weight a B H c v hv hb J) _
      push Not at hb
      obtain ⟨i,hi⟩ := hb
      exact dvd_mul_of_dvd_left (hz ⟨a,ha⟩ v i hi) _
    have hr : (X-C a)^J ∣ Y - boxSum q v * L := hl a ha v
    rw [mul_sub] at hd
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hd hr
  have hdeg : f.natDegree ≤ A.card*J-1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · have hb := box_degree q v (D := A.card*J-1-d*(t+J))
        (fun i => by have := hq i; unfold t; omega)
      have hd : D.natDegree ≤ d*(t+J) := nodes_degree _ _
      exact natDegree_mul_le.trans (by unfold t at *; omega)
    · have hb := short_degree t w v (D := A.card*J-1-d*J)
        (fun u => by have := hw u; omega)
      have := Nat.mul_le_mul_left d (Nat.le_add_left J (Nat.card H))
      exact hb.trans (by omega)
  symm
  apply sub_eq_zero.mp
  change f = 0
  by_contra hn
  have hd : (∏ a ∈ A, (X-C a)^J) ∣ f := by
    apply prod_dvd_of_coprime _ hdiv
    intro a _ b _ hab
    exact (pairwise_coprime_X_sub_C (s := id) Function.injective_id hab).pow
  have hh := natDegree_le_of_dvd hd hn
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)] at hh
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,sum_const,smul_eq_mul] at hh
  omega

end
end Paley.Raise

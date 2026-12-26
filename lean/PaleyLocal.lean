import PaleyReduction
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The local congruence of Section 3. The cleared series is evaluated
directly in a ring with a nilpotent z, without dividing by T+v. -/
namespace Paley
open Polynomial Finset
variable {R : Type*} [CommRing R] {z : R} {J : ℕ}

noncomputable def series (t J : ℕ) (U z : R) : R :=
  ∑ i ∈ range J, (t.multichoose i : R) * U^(J-i) * z^i

theorem series_step (hz : z^J = 0) (U : R) (t : ℕ) :
    (U-z)*series (t+1) J U z = U*series t J U z := by
  let f := fun n i => (Nat.multichoose n i : R) * U^(J-i) * z^i
  have he : U * series (t+1) J U z - U * series t J U z =
      z * series (t+1) J U z := by
    change U * (∑ i ∈ range J, f (t+1) i) - U * (∑ i ∈ range J, f t i) =
      z * (∑ i ∈ range J, f (t+1) i)
    simp only [mul_sum,← sum_sub_distrib]
    let g := fun i => U * f (t+1) i - U * f t i
    have h0 : g 0 = 0 := by simp [g,f]
    have hj : g J = 0 := by simp [g,f,hz]
    have hc : (∑ i ∈ range J, g i) = ∑ i ∈ range J, g (i+1) := by
      have h := sum_range_succ' g J
      rwa [sum_range_succ,h0,hj,add_zero,add_zero] at h
    refine hc.trans (sum_congr rfl ?_)
    intro i hi
    have h := mem_range.mp hi
    dsimp only [g,f]
    rw [Nat.multichoose_succ_succ,Nat.cast_add,pow_succ z,
      show J-i = J-(i+1)+1 by omega,pow_succ U]
    ring
  linear_combination he

theorem series_eval (hz : z^J = 0) (U : R) (t : ℕ) :
    (U-z)^t * series t J U z = U^(t+J) := by
  induction t with
  | zero =>
    cases J with
    | zero => simpa [series] using hz.symm
    | succ J =>
      rw [series,sum_eq_single_of_mem 0 (by simp)]
      · simp
      · intro i _ hi
        cases i with
        | zero => contradiction
        | succ i => simp
  | succ t ih =>
    rw [pow_succ,mul_assoc,series_step hz,mul_left_comm,ih,← pow_succ']
    congr 1
    omega

theorem series_at_zero (hz : z^J = 0) (t : ℕ) : series t J z z = 0 := by
  apply sum_eq_zero
  intro i hi
  have h := mem_range.mp hi
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel h.le,hz,mul_zero]

theorem diagonal_sum (f : ℕ → ℕ → R) (h : ∀ i j, J ≤ i+j → f i j = 0) :
    (∑ i ∈ range J, ∑ j ∈ range J, f i j) =
      ∑ k ∈ range J, ∑ i ∈ range (k+1), f i (k-i) := by
  have he : (∑ i ∈ range J, ∑ j ∈ range J, f i j) =
      ∑ i ∈ range J, ∑ j ∈ range (J-i), f i j := by
    apply sum_congr rfl
    intro i _
    exact (sum_subset (range_mono (Nat.sub_le J i)) (fun j _ hj =>
      h i j (by rw [mem_range] at hj; omega))).symm
  rw [he,sum_sigma',sum_sigma']
  apply sum_bij' (fun x _ => ⟨x.1+x.2,x.1⟩) (fun x _ => ⟨x.2,x.1-x.2⟩)
  all_goals
    rintro ⟨i,j⟩ hmem
    simp only [mem_sigma,mem_range] at hmem ⊢
    first | omega | simp; try omega

theorem series_product (hz : z^J = 0) (U V : R) (t : ℕ) :
    series t J U z * series t J V z =
      ∑ k ∈ range J, z^k * ∑ i ∈ range (k+1),
        (↑((t+i-1).choose i * (t+(k-i)-1).choose (k-i)) : R) * U^(J-i) * V^(J-(k-i)) := by
  unfold series
  rw [sum_mul]
  simp only [mul_sum]
  rw [diagonal_sum _ (by
    intro i j hij
    have h0 : z^(i+j) = 0 := pow_eq_zero_of_le hij hz
    rw [pow_add] at h0
    linear_combination (↑(t.multichoose i) * U^(J-i) * ↑(t.multichoose j) * V^(J-j)) * h0)]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i hi => ?_
  have he : z^k = z^i*z^(k-i) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [he,Nat.multichoose_eq,Nat.multichoose_eq,Nat.cast_mul]
  ring

/-- At a zero coordinate both cleared expressions vanish. In the other
case only the t-th power equality is needed. -/
theorem series_coset (hz : z^J = 0) (U c : R) (t : ℕ)
    (h : U = z ∨ (U-z)^t = c^t) :
    c^t * series t J U z = U^(t+J) := by
  rcases h with rfl | h
  · rw [series_at_zero hz,mul_zero,pow_add,hz,mul_zero]
  · rw [← h,series_eval hz]

section Prime
variable {p : ℕ} [Fact p.Prime]

theorem coset_power {a u : ZMod p} {B : Finset (ZMod p)} (hu : u ∈ B)
    (H : Subgroup (ZMod p)ˣ) (c : ZMod p → (ZMod p)ˣ)
    (h : u ∉ exceptions B H c a) :
    a+u = 0 ∨ (a+u)^(Nat.card H) = (↑(c a) : ZMod p)^(Nat.card H) := by
  classical
  by_cases hz : a+u = 0
  · exact Or.inl hz
  have hx : ∃ k : H, a+u = ↑(c a * k.val) := by
    by_contra hk
    exact h (mem_filter.mpr ⟨hu,hz,hk⟩)
  obtain ⟨k,hk⟩ := hx
  have ht : k.val^(Nat.card H) = 1 := congrArg Subtype.val (pow_card_eq_one' (x := k))
  right
  rw [hk,← Units.val_pow_eq_pow_val,mul_pow,ht,mul_one,Units.val_pow_eq_pow_val]

/-- The local series identity for the actual two-coordinate weight
defined in the agreement statement, including coincident zero labels. -/
theorem local_weight (a : ZMod p) (B : Finset (ZMod p))
    (H : Subgroup (ZMod p)ˣ) (c : ZMod p → (ZMod p)ˣ) (v : Fin 2 → ZMod p)
    (hv : ∀ i, v i ∈ B) (hg : ∀ i, v i ∉ exceptions B H c a) (J : ℕ) :
    let t := Nat.card H
    (X-C a)^J ∣ ((X+C (v 0))*(X+C (v 1)))^(t+J) -
      (C (↑(c a) : ZMod p))^(2*t) *
      ∑ j : Fin J, (X-C a)^j.val * weight t J j v := by
  intro t
  let I : Ideal (ZMod p)[X] := Ideal.span {(X-C a)^J}
  let π := Ideal.Quotient.mk I
  let z := π (X-C a)
  let U := fun i => π (X+C (v i))
  let w := π (C (↑(c a) : ZMod p))
  have hz : z^J = 0 := by
    unfold z
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have h (i : Fin 2) : w^t * series t J (U i) z = U i ^ (t+J) := by
    apply series_coset hz
    have he : U i - z = π (C (a+v i)) := by
      unfold U z
      rw [← map_sub,map_add]
      congr 1
      ring
    rcases coset_power (hv i) H c (hg i) with h|h
    · left
      rw [h,map_zero,map_zero] at he
      exact sub_eq_zero.mp he
    · right
      change (a+v i)^t = _^t at h
      rw [he,← map_pow,← map_pow,h,map_pow,map_pow]
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  change π _ = 0
  rw [map_sub,sub_eq_zero,map_pow,map_mul,map_mul,map_pow,map_sum]
  have hs : (∑ j : Fin J, π ((X-C a)^j.val * weight t J j v)) =
      series t J (U 0) z * series t J (U 1) z := by
    rw [series_product hz,← Fin.sum_univ_eq_sum_range]
    simp only [U,z,weight,map_mul,map_pow,map_sum,map_natCast]
  rw [hs, mul_pow,← h 0,← h 1]
  change _ = w^(2*t)*_
  rw [two_mul,pow_add]
  ring
end Prime

section Global
variable {p e : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {H : Subgroup (ZMod p)ˣ}
  {c : ZMod p → (ZMod p)ˣ}

theorem weight_degree (t J : ℕ) (j : Fin J) (v : Fin 2 → ZMod p) :
    (weight t J j v).natDegree ≤ 2*J := by
  unfold weight
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add_right natDegree_mul_le _).trans
  rw [natDegree_natCast,natDegree_pow_X_add_C,natDegree_pow_X_add_C]
  omega

theorem box_degree (Q : Box p e) (v : Fin 2 → ZMod p) {D : ℕ}
    (hq : ∀ i j, (Q i j).natDegree ≤ D) : (boxValue Q v).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero]
  exact hq i j

/-- Local outputs of the short-list reduction. The last field is a
polynomial congruence, before the zero and exception cases are resolved. -/
structure Reduced (A B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (Q : Box p e) (W : Fin J → Box p e) : Prop where
  boundQ : ∀ i j, (Q i j).natDegree + 2*(Nat.card H + J) < A.card*J
  boundW : ∀ l i j, (W l i j).natDegree + 2*J < A.card*J
  reduce : ∀ a ∈ A, ∀ v : Fin 2 → ZMod p, (∀ i, v i ∈ B) →
    let t := Nat.card H
    (X-C a)^J ∣ (∑ j, boxValue (W j) v * weight t J j v) -
      boxValue Q v * ((C (↑(c a) : ZMod p))^(2*t) *
        ∑ j : Fin J, (X-C a)^j.val * weight t J j v)

theorem Reduced.agrees {Q : Box p e} {W : Fin J → Box p e}
    (h : Reduced A B H c Q W) (he : 0 < e) (hj : 0 < J)
    (vanish : ∀ a ∈ A, ∀ v : Fin 2 → ZMod p, (∃ i, v i ∈ exceptions B H c a) →
      (X-C a)^J ∣ boxValue Q v)
    (hne : ∃ v, (∀ i, v i ∈ B) ∧ boxValue Q v ≠ 0) :
    Agreement B (Nat.card H) e J := by
  classical
  refine ⟨Q,W,hne,?_⟩
  intro v hv
  let t := Nat.card H
  let D := ((X+C (v 0))*(X+C (v 1)))^(t+J)
  let Y := ∑ j, boxValue (W j) v * weight t J j v
  let f := boxValue Q v * D - Y
  have hdiv (a) (ha : a ∈ A) : (X-C a)^J ∣ f := by
    let L := (C (↑(c a) : ZMod p))^(2*t) *
      ∑ j : Fin J, (X-C a)^j.val * weight t J j v
    have hd : (X-C a)^J ∣ boxValue Q v * (D-L) := by
      by_cases hb : ∀ i, v i ∉ exceptions B H c a
      · exact dvd_mul_of_dvd_right (local_weight a B H c v hv hb J) _
      · push Not at hb
        exact dvd_mul_of_dvd_left (vanish a ha v hb) _
    have hr : (X-C a)^J ∣ Y - boxValue Q v * L := h.reduce a ha v hv
    rw [mul_sub] at hd
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hd hr
  have h0 := h.boundQ ⟨0,he⟩ ⟨0,he⟩
  have h1 := h.boundW ⟨0,hj⟩ ⟨0,he⟩ ⟨0,he⟩
  have hdeg : f.natDegree ≤ A.card*J-1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · have hq := box_degree Q v (D := A.card*J-1-2*(t+J))
        (fun i j => by have := h.boundQ i j; unfold t; omega)
      have hd : D.natDegree ≤ 2*(t+J) := by
        unfold D
        rw [mul_pow]
        apply natDegree_mul_le.trans
        rw [natDegree_pow_X_add_C,natDegree_pow_X_add_C]
        omega
      exact natDegree_mul_le.trans (by unfold t at *; omega)
    · apply natDegree_sum_le_of_forall_le
      intro j _
      have hw := box_degree (W j) v (D := A.card*J-1-2*J)
        (fun i k => by have := h.boundW j i k; omega)
      have hd := weight_degree t J j v
      exact natDegree_mul_le.trans (by omega)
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
/-- The short generating list and degree constraints, isolated
from the verified coset and exceptional-slice calculations. -/
def Compression (A B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (e J : ℕ) : Prop :=
  ∀ s : ∀ a : A, Nodes B (exceptions B H c a) e,
    ∃ test : Data A 2 J s →ₗ[ZMod p] (Fin (sliceCost (Nat.card H) 2 e J) → ZMod p),
      ∀ x, test x = 0 → x ≠ 0 →
        ∃ (Q : Box p e) (W : Fin J → Box p e), Reduced A B H c Q W ∧
          ∀ v, (boxValue Q v).comp (-X) = slicePoly s v x

theorem construction_of_compression (he : 0 < e) (hj : 0 < J)
    (h : Compression A B H c e J) : Construction A B H c e J := by
  intro s
  obtain ⟨test,ht⟩ := h s
  refine ⟨test,?_⟩
  rintro x hx ⟨v,hv,hn⟩
  have hx' : x ≠ 0 := by
    intro hz
    exact hn (by rw [hz,map_zero])
  obtain ⟨Q,W,hr,hq⟩ := ht x hx hx'
  apply hr.agrees he hj
  · rintro a ha w ⟨i,hi⟩
    obtain ⟨g,hg⟩ := slice_vanish s (a := ⟨a,ha⟩) (v := w) (i := i) x hi
    have ht' := congrArg (fun f : (ZMod p)[X] => f.comp (-X)) ((hq w).trans hg)
    dsimp only at ht'
    rw [comp_assoc,neg_comp,X_comp,neg_neg,comp_X,mul_comp,pow_comp,sub_comp,
      X_comp,C_comp,map_neg,show -X - -C a = -(X-C a) by ring,neg_eq_neg_one_mul,mul_pow] at ht'
    rw [ht']
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · refine ⟨v,hv,?_⟩
    intro h0
    exact hn (by rw [← hq,h0,zero_comp])

/-- Reduction used by the two independent constructions. -/
theorem theorem_one_reduction (w : Window p (Nat.card H) B.card e J)
    (shortList : Compression A B H c e J) (encoding : Encoding B (Nat.card H) e J) :
    A.card*e*J ≤ 2*J*defect A B H c + 2*Nat.card H*e + 4*e*J + 4*J^2 :=
  explicit_reduction w (construction_of_compression w.pos (w.size.trans_le w.nj) shortList)
    encoding

end Global
end Paley

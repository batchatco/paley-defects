import PaleySeriesODE

/-! The same finite product supplies both the local identity and the
recurrence. No division by a grid label is needed. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

def productW (t J : ℕ) (v : Fin d → ZMod p) :=
  ∏ i, truncW t J (node (v i))

theorem productW_coeff (t J n : ℕ) (v : Fin d → ZMod p) :
    (productW t J v).coeff n = weight t J n v := by
  unfold productW truncW
  rw [prod_univ_sum,finsetSum_coeff,weight,test]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib,← map_prod,prod_pow_eq_pow_sum,coeff_C_mul_X_pow,diagonal]
  change (if n = wt a then _ else _) = _
  by_cases hn : wt a = n
  · simp only [hn,ite_true,Rec.single,prod_mul_distrib,denom,map_prod,map_natCast]
  simp [hn,Ne.symm hn]

section
variable {K : Type*} [CommRing K]
theorem map_productW (φ : (ZMod p)[X] →+* K) {z : K} (hz : z^J = 0)
    (t : ℕ) (v : Fin d → ZMod p) :
    (∑ i : Fin J, z^i.val * φ (weight t J i.val v)) =
      ∏ i, series t J (φ (node (v i))) z := by
  have he (P : (ZMod p)[X][X]) : P.eval₂ φ z =
      ∑ i ∈ range J, φ (P.coeff i)*z^i := by
    rw [eval₂_eq_sum_range]
    let f := fun i => φ (P.coeff i)*z^i
    refine Eq.trans (sum_subset (f := f) (range_mono (Nat.le_max_left _ J)) ?_)
      (sum_subset (range_mono (Nat.le_max_right _ J)) ?_).symm
    · intro i _ hi
      have hh : P.natDegree < i := by rw [mem_range] at hi; omega
      simp [f,coeff_eq_zero_of_natDegree_lt hh]
    · intro i _ hi
      have hh : J ≤ i := by rw [mem_range] at hi; omega
      simp [f,pow_eq_zero_of_le hh hz]
  rw [← show (productW t J v).eval₂ φ z = ∑ i : Fin J, z^i.val * φ (weight t J i.val v) from by
    rw [he,← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by rw [productW_coeff,mul_comm]]
  simp only [productW,eval₂_finsetProd,truncW,eval₂_finsetSum,eval₂_mul,eval₂_C,
    eval₂_pow,eval₂_X,Rec.single,map_mul,map_natCast,map_pow,eval₂_natCast,series]
end

theorem grid_weight (a : ZMod p) (B : Finset (ZMod p))
    (H : Subgroup (ZMod p)ˣ) (c : ZMod p → (ZMod p)ˣ) (v : Fin d → ZMod p)
    (hv : ∀ i, v i ∈ B) (hg : ∀ i, v i ∉ exceptions B H c a) (J : ℕ) :
    let t := Nat.card H
    (X-C a)^J ∣ nodes v ^ (t+J) -
      (C (↑(c a) : ZMod p))^(d*t) *
      ∑ j : Fin J, (X-C a)^j.val * weight t J j.val v := by
  intro t
  let I : Ideal (ZMod p)[X] := Ideal.span {(X-C a)^J}
  let π := Ideal.Quotient.mk I
  let z := π (X-C a)
  let w := π (C (↑(c a) : ZMod p))
  have hz : z^J = 0 := by
    unfold z
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have h (i : Fin d) : w^t * series t J (π (node (v i))) z = (π (node (v i))) ^ (t+J) := by
    apply series_coset hz
    have he : π (node (v i)) - z = π (C (a+v i)) := by
      unfold z node
      rw [← map_sub,map_add,map_neg]
      congr 1; ring
    rcases coset_power (hv i) H c (hg i) with h|h
    · left
      rw [h,map_zero,map_zero] at he
      exact sub_eq_zero.mp he
    · right
      change (a+v i)^t = _^t at h
      rw [he,← map_pow,← map_pow,h,map_pow,map_pow]
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  change π _ = 0
  rw [map_sub,sub_eq_zero,map_pow,map_mul,map_pow,map_sum]
  simp only [map_mul,map_pow]
  rw [map_productW π hz,nodes,map_prod,← prod_pow]
  simp_rw [← h]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm t d]

end
end Paley.Raise

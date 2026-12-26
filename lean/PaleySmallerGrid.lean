import PaleyFold

/-! Passing to the smaller grid. The g^h divisibility at weight h lets
us clear just M powers at every coordinate, including repeated labels. -/
namespace Paley.Growing
open Polynomial Finset
noncomputable section
variable {p M l : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
  {V I σ : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype I] [Fintype σ]

def denom (v : σ → ZMod p) (r : ℕ) (a : σ → ℕ) :=
  ∏ j, node (v j)^(r-a j)

theorem denom_degree (v : σ → ZMod p) (a : σ → ℕ) :
    (denom v M a).natDegree ≤ Fintype.card σ * M := by
  apply (natDegree_prod_le _ _).trans
  simpa only [card_univ,smul_eq_mul] using
    sum_le_card_nsmul univ (fun j => (node (v j)^(M-a j)).natDegree) M
      (fun j _ => by rw [natDegree_pow,node,natDegree_X_sub_C,mul_one]; omega)

theorem denom_factor (v : σ → ZMod p) (a : σ → ℕ) (ha : ∀ j, a j ≤ M) :
    denom v M a * (∏ j, node (v j))^l = denom v (M+l) a := by
  rw [denom,← Finset.prod_pow,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← pow_add, show M - a j + l = M+l-a j by have := ha j; omega]

variable (C' : ℕ → I → V →ₗ[ZMod p] (ZMod p)[X]) (w : I → ℕ) (α : I → σ → ℕ)
  (hw : ∀ i j, α i j ≤ w i) {x : V}
  (ht : ∀ i a, l < a+w i → C' a i x = 0)

include hw ht in
theorem grid_local {u : ZMod p} (hu : u ∈ B) (hm : M ≤ p)
    (v : σ → ZMod p)
    (grid : ∑ i, foldAt C' l (node u) i x * denom v (M+l) (α i) = 0) :
    node u^M ∣ ∑ i, remAt C' B M l i x * denom v M (α i) := by
  by_cases he : ∃ j, v j = u
  · obtain ⟨j,hj⟩ := he
    apply dvd_sum
    intro i _
    have h1 : node u ^ (w i) ∣ remAt C' B M l i x :=
      (pow_dvd_pow_of_dvd (dvd_prod_of_mem node hu) _).trans (rem_weight C' (ht i)).1
    have h2 : node u^(M-α i j) ∣ denom v M (α i) := by
      rw [← hj]
      exact dvd_prod_of_mem (fun t => node (v t)^(M-α i t)) (mem_univ j)
    have hd := mul_dvd_mul h1 h2
    rw [← pow_add] at hd
    exact (pow_dvd_pow _ (by have := hw i j; omega)).trans hd
  push Not at he
  have hcop : IsCoprime (node u) (∏ j, node (v j)) := by
    apply IsCoprime.prod_right
    intro j _
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (fun h => he j (neg_injective h.symm))))
  apply (hcop.pow (n := l)).dvd_of_dvd_mul_right
  rw [sum_mul]
  have hd : node u^M ∣ (∑ i, foldAt C' l (node u) i x * denom v (M+l) (α i)) -
      ∑ i, remAt C' B M l i x * denom v M (α i) * (∏ j, node (v j))^l := by
    rw [← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rw [mul_assoc]
    by_cases h : M ≤ w i
    · rw [(rem_weight C' (ht i)).2 h,zero_mul,sub_zero]
      have hc := rem_congr C' (l := l) hu hm i x
      rw [(rem_weight C' (ht i)).2 h,sub_zero] at hc
      exact dvd_mul_of_dvd_left hc _
    rw [denom_factor _ _ (fun j => (hw i j).trans (by omega : w i ≤ M)),← sub_mul]
    exact dvd_mul_of_dvd_left (rem_congr C' hu hm i x) _
  rwa [grid,zero_sub,dvd_neg] at hd

include hw ht in
theorem smaller_grid (hm : M ≤ p) (v : σ → ZMod p)
    (grid : ∀ u ∈ B, ∑ i, foldAt C' l (node u) i x * denom v (M+l) (α i) = 0)
    (deg : ∀ i, (remAt C' B M l i x).degree < ↑(B.card*M-Fintype.card σ*M)) :
    ∑ i, remAt C' B M l i x * denom v M (α i) = 0 := by
  by_contra hn
  have h := multiplicity_budget B hn (fun u hu =>
    grid_local C' w α hw ht hu hm v (grid u hu))
  by_cases hz : B.card*M = 0
  · apply hn
    refine sum_eq_zero fun i _ => ?_
    have hd := deg i
    rw [hz,Nat.zero_sub,degree_lt_iff_coeff_zero] at hd
    have hd : remAt C' B M l i x = 0 := Polynomial.ext fun j => by rw [hd j (Nat.zero_le _),coeff_zero]
    rw [hd,zero_mul]
  have hle : (∑ i, remAt C' B M l i x * denom v M (α i)).natDegree ≤ B.card*M-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    by_cases hi : remAt C' B M l i x = 0
    · simp [hi]
    have hd := (natDegree_lt_iff_degree_lt hi).mpr (deg i)
    exact natDegree_mul_le.trans ((Nat.add_le_add_left (denom_degree v (α i)) _).trans
      (by omega))
  omega
end
end Paley.Growing

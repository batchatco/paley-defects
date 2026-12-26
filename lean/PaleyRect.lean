import PaleyFiltration

/-! Clearing the grid equations at arbitrary cutoffs and interpolation
in the remaining coordinates. -/
namespace Paley.Growing
open Polynomial Finset Module
noncomputable section
variable {p l r M R q : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
  {I σ V : Type*} [Fintype I] [Fintype σ] [AddCommGroup V] [Module (ZMod p) V]
  {C' : Coeff p V I} {α : I → σ → ℕ} {x : V}

def rect (C' : Coeff p V I) (α : I → σ → ℕ) (x : V) (u : ZMod p)
    (v : σ → ZMod p) (l r : ℕ) :=
  ∑ i, foldAt C' l (node u) i x * denom v r (α i)

theorem rect_scale (ht : x ∈ initialSpace C' α (l+1)) (hr : l ≤ r)
    (u : ZMod p) (v : σ → ZMod p) (a b : ℕ) :
    rect C' α x u v (l+a) (r+b) =
    (node u ^ a * (∏ j, node (v j))^b) * rect C' α x u v l r := by
  unfold rect
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hfold (m : ℕ) (hm : l ≤ m) : foldAt C' m (node u) i x =
      ∑ t ∈ range (l+1), node u ^ (m-t) * C' t i x := by
    rw [foldAt_apply]
    exact (sum_subset (range_mono (by omega)) (fun t _ h => by
      rw [mem_range] at h
      rw [ht i t (by omega),mul_zero])).symm
  have h1 : foldAt C' (l+a) (node u) i x = node u ^ a * foldAt C' l (node u) i x := by
    rw [hfold _ (by omega),hfold _ le_rfl,mul_sum]
    refine sum_congr rfl fun t ht' => ?_
    rw [mem_range] at ht'
    rw [show l+a-t = a+(l-t) by omega,pow_add,mul_assoc]
  rw [h1]
  by_cases hi : total α i ≤ r
  · rw [← denom_factor v _ (fun j => (total_le α i j).trans hi)]
    ring
  have hz : foldAt C' l (node u) i x = 0 := by
    rw [foldAt_apply]
    exact sum_eq_zero fun t _ => by rw [ht i t (by omega),mul_zero]
  rw [hz,mul_zero,zero_mul,zero_mul,mul_zero]

theorem rect_change (ht : x ∈ initialSpace C' α (l+1)) (hr : l ≤ r)
    (hR : x ∈ initialSpace C' α (R+1)) (u : ZMod p) (v : σ → ZMod p)
    (hz : rect C' α x u v R R = 0) : rect C' α x u v l r = 0 := by
  have hn : node u ^ R * (∏ j, node (v j)) ^ R ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
      (pow_ne_zero _ (prod_ne_zero_iff.mpr fun j _ => X_sub_C_ne_zero _))
  apply mul_left_cancel₀ hn
  rw [← rect_scale ht hr,add_comm l R,add_comm r R,rect_scale hR le_rfl,hz,mul_zero,mul_zero]

theorem many_interpolate (hα : Function.Injective α) (hq : q < B.card)
    (L : I → (ZMod p)[X]) (ht : ∀ i, q < total α i → L i = 0)
    (hz : ∀ v : σ → ZMod p, (∀ j, v j ∈ B) → ∑ i, L i * denom v q (α i) = 0)
    (i : I) : L i = 0 := by
  classical
  by_cases hi : q < total α i
  · exact ht i hi
  let e := fun i : I => Finsupp.equivFunOnFinite.symm (fun j => q-α i j)
  let f : MvPolynomial σ (ZMod p)[X] := ∑ i, MvPolynomial.monomial (e i) (L i)
  have hinj : Function.Injective (node (p := p)) := by
    intro u v h
    exact neg_injective (C_injective (sub_right_inj.mp h))
  have hf : f = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset f (fun _ => B.image node)
    · intro j
      rw [card_image_of_injective _ hinj]
      refine lt_of_le_of_lt ((MvPolynomial.degreeOf_sum_le _ _ _).trans ?_) hq
      refine Finset.sup_le fun k _ => MvPolynomial.degreeOf_le_iff.mpr ?_
      intro m hm
      have hne := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_monomial] at hne
      by_cases he : e k = m
      · rw [← he]
        exact Nat.sub_le _ _
      simp [he] at hne
    · intro y hy
      choose v hv he using fun j => mem_image.mp (hy j)
      rw [show y = fun j => node (v j) from (funext he).symm]
      unfold f
      rw [map_sum]
      refine Eq.trans (sum_congr rfl ?_) (hz v hv)
      intro k _
      rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
      rfl
  have he := congrArg (fun z : MvPolynomial σ (ZMod p)[X] => z.coeff (e i)) hf
  simp only [f,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,AddMonoidAlgebra.coeff_zero] at he
  rw [sum_eq_single_of_mem i (mem_univ i),ite_eq_left rfl] at he
  · exact he
  intro j _ hji
  split
  · rename_i h
    by_cases hj : q < total α j
    · exact ht j hj
    apply False.elim (hji (hα ?_))
    funext t
    have ht' := DFunLike.congr_fun h t
    simp only [e,Finsupp.equivFunOnFinite_symm_apply_apply] at ht'
    have := total_le α j t
    have := total_le α i t
    omega
  rfl

theorem grid_minimum (hα : Function.Injective α) (ht : x ∈ initialSpace C' α (q+1))
    (hn : ∃ i a, a+total α i = q ∧ C' a i x ≠ 0)
    (grid : ∀ u ∈ B, ∀ v : σ → ZMod p, (∀ j, v j ∈ B) → rect C' α x u v q q = 0) :
    B.card ≤ q := by
  by_contra! hq
  obtain ⟨i,a,ha,hne⟩ := hn
  apply hne
  apply reversed_interpolation (fun j => C' j i x) hq _ a (by omega)
  intro u hu
  have he := many_interpolate hα hq (fun k => foldAt C' q (node u) k x) (by
    intro k hk
    rw [foldAt_apply]
    exact sum_eq_zero fun t _ => by rw [ht k t (by omega),mul_zero]) (grid u hu) i
  rw [foldAt_apply] at he
  exact Eq.trans (sum_congr rfl fun j _ => mul_comm _ _) he
end
end Paley.Growing

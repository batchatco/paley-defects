import PaleyBasis

/-! Evaluation of normalized coefficient arrays on a reciprocal grid. -/
namespace Paley.Norm
open Polynomial Finset Matrix
variable {p s R b P a q : ℕ} [Fact p.Prime]

noncomputable def value (q : ℕ) (D : Arr p) (u v : ZMod p) :=
  ∑ j ∈ range (q+1), (∑ i ∈ range (q-j+1), D i j * (X-C (-u))^(q-i)) *
    (X-C (-v))^(q-j)

theorem change_cutoff {D : Arr p} (hq : q ≤ R)
    (hz : ∀ i j, q < i+j → D i j = 0) (u v : ZMod p) :
    value R D u v =
      ((X-C (-u))*(X-C (-v)))^(R-q) * value q D u v := by
  unfold value
  rw [← sum_subset (range_mono (by omega : q+1 ≤ R+1)) (by
    intro j _ hj
    rw [mem_range] at hj
    rw [sum_eq_zero (fun i _ => by rw [hz i j (by omega),zero_mul]),zero_mul])]
  rw [mul_pow,mul_sum]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [← sum_subset (range_mono (by omega : q-j+1 ≤ R-j+1)) (by
    intro i _ hi
    rw [mem_range] at hi
    rw [hz i j (by omega),zero_mul])]
  rw [sum_mul,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show R-i = R-q+(q-i) by omega,show R-j = R-q+(q-j) by omega,
    pow_add,pow_add]
  ring

omit [Fact p.Prime] in
theorem top_degree {D : Arr p} (hne : D ≠ 0) (h : ∀ i j, R ≤ i+j → D i j = 0) :
    ∃ q < R, (∃ i j, i+j = q ∧ D i j ≠ 0) ∧ ∀ i j, q < i+j → D i j = 0 := by
  classical
  let S := (range R).filter fun q => ∃ i j, i+j = q ∧ D i j ≠ 0
  have hs : S.Nonempty := by
    have he : ∃ i j, D i j ≠ 0 := by
      by_contra! hz
      exact hne (funext fun i => funext fun j => hz i j)
    obtain ⟨i,j,hn⟩ := he
    exact ⟨i+j,mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge (hn ∘ h i j)),i,j,rfl,hn⟩⟩
  obtain ⟨q,hq,hm⟩ := S.exists_max_image id hs
  obtain ⟨hr,ht⟩ := mem_filter.mp hq
  refine ⟨q,mem_range.mp hr,ht,?_⟩
  intro i j hj
  by_contra hn
  exact hj.not_ge (hm (i+j) (mem_filter.mpr
    ⟨mem_range.mpr (lt_of_not_ge (hn ∘ h i j)),i,j,rfl,hn⟩))

noncomputable def table (B : Finset (ZMod p)) (s : ℕ) (tag : Fin a → Tags R b) :
    Matrix (B × B) (Fin a) (ZMod p)[X] :=
  Matrix.of fun z l => value R (col p s (tag l)) z.1 z.2

theorem table_degree (B : Finset (ZMod p)) (tag : Fin a → Tags R b)
    (y : B × B) (l : Fin a) : (table B s tag y l).natDegree ≤ 2*R := by
  unfold table
  rw [of_apply]
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  rw [two_mul]
  apply Nat.add_le_add
  · apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_mul_le.trans
    rw [col,natDegree_C,natDegree_pow,natDegree_X_sub_C,zero_add,mul_one]
    exact Nat.sub_le _ _
  · rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    exact Nat.sub_le _ _

theorem table_value (B : Finset (ZMod p)) (tag : Fin a → Tags R b)
    (x : Fin a → (ZMod p)[X]) (z : B × B) :
    (table B s tag *ᵥ x) z = value R (combine s tag x) z.1 z.2 := by
  change (∑ l, value R (col p s (tag l)) z.1 z.2 * x l) = _
  simp only [value,combine_apply,col,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact sum_congr rfl fun l _ => by ring

/-- Any nonzero bounded coefficient vector killed by the grid matrix
gives the exact input expected by the verified descent. -/
theorem make_grid {B : Finset (ZMod p)} {tag : Fin a → Tags R b}
    (hi : LinearIndependent (ZMod p)[X] (col p s ∘ tag))
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (D : Coeffs p V) (x : V) (y : Fin a → (ZMod p)[X])
    (hyd : ∀ i, (y i).natDegree ≤ P) (hy : y ≠ 0)
    (he : ∀ i j, D i j x = combine s tag y i j) (hh : table B s tag *ᵥ y = 0) :
    ∃ q g, q < R ∧ GridVector D x B s q b P g := by
  have hn : combine s tag y ≠ 0 := by
    intro hz
    rw [combine,Fintype.linearCombination_apply] at hz
    exact hy (funext (Fintype.linearIndependent_iff.mp hi y hz))
  obtain ⟨q,hq,⟨i,j,hij,hne⟩,hz⟩ := top_degree hn (fun _ _ => combine_above tag y)
  obtain ⟨g,hd,hc,hg⟩ := combine_layers (s := s) tag y hyd
  refine ⟨q,g,hq,⟨i,j,hij,by rwa [he]⟩,fun k l h => by rw [he,hz k l h],
    fun k l _ => (he k l).trans (hg k l),hd,hc,?_⟩
  intro u hu v hv
  have h := congrFun hh (⟨u,hu⟩,⟨v,hv⟩)
  rw [table_value,change_cutoff hq.le hz] at h
  simp only [he]
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (mul_ne_zero
    (X_sub_C_ne_zero (-u)) (X_sub_C_ne_zero (-v))))
end Paley.Norm

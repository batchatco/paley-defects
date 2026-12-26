import PaleyTrim

/-! Transport a filtered smaller kernel into the next evaluation matrix. -/
namespace Paley.Growing
open Module Polynomial Finset Matrix
noncomputable section
variable {p s R M j E m : ℕ} [Fact p.Prime] {J : Type*} [Fintype J]

def liftAtom (p s : ℕ) [Fact p.Prime] (t : Tag (Fin m) j E) (a : ℕ) (i : Tail m j) :=
  embed p (C (atom p s t a i))

theorem lift_mem (y : ℕ → Tail m j → ZMod p) (hy : y ∈ largeSpace p s j E (Fin m)) :
    (fun a i => embed p (C (y a i))) ∈ Submodule.span (Rat p)
      (Set.range (liftAtom p s ∘ basisTags p s j E (Fin m))) := by
  have he : Submodule.span (ZMod p) (Set.range (atom p s ∘ basisTags p s j E (Fin m))) =
      largeSpace p s j E (Fin m) :=
    (Classical.choose_spec (basis_tags p s j E (Fin m))).2
  rw [← he] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t,rfl⟩ := hy
    exact Submodule.subset_span ⟨t,rfl⟩
  | zero =>
    simp only [Pi.zero_apply,map_zero]
    exact Submodule.zero_mem _
  | add _ _ _ _ hf hg =>
    simp only [Pi.add_apply,map_add]
    exact Submodule.add_mem _ hf hg
  | smul a _ _ hf =>
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    exact Submodule.smul_mem _ (embed p (C a)) hf

theorem trim_extend (h : j ≤ R) {y : Tail (m+1) R → Rat p}
    (hy : y ∈ extend (smallSpace p s R M E (Fin (m+1)))) :
    trim m h y ∈ Submodule.span (Rat p)
      (Set.range (liftAtom p s ∘ basisTags p s j E (Fin m))) := by
  unfold extend at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u,rfl⟩ := hy
    convert lift_mem _ (trim_space h u.property) using 1
    funext a i
    simp only [trim,LinearMap.pi_apply]
    split
    · split
      · rfl
      · simp
    simp
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul a _ _ hf => rw [map_smul]; exact Submodule.smul_mem _ _ hf

def assemble (p s : ℕ) [Fact p.Prime] (τ : J → Tag (Fin m) j E) :=
  Fintype.linearCombination (Rat p) (liftAtom p s ∘ τ)

def place (u : ZMod p) (v : Fin m → ZMod p) : Fin (m+1) → ZMod p :=
  Fin.cons (α := fun _ => ZMod p) u v

theorem join_denom (h : j ≤ R) (z : Fin j × Tail m j) (u : ZMod p)
    (v : Fin m → ZMod p) :
    denom (place u v) j (coords (joinIndex h z)) =
      node u ^ (j-z.1.val) * denom v j (coords z.2) := by
  unfold denom
  rw [Fin.prod_univ_succ]
  simp only [coords,place,joinIndex,Fin.cons_zero,Fin.cons_succ,Fin.val_castLE]

theorem assemblage (B : Finset (ZMod p)) (τ : J → Tag (Fin m) j E)
    (z : B × (Fin m → B)) (v : J → Rat p) :
    ((matrix B τ s).map (embed p) *ᵥ v) z =
      ∑ i : Tail m j, ∑ a : Fin j, assemble p s τ v a.val i *
        embed p (node z.1.val ^ (j-a.val) * denom (fun t => (z.2 t).val) j (coords i)) := by
  simp only [mulVec_apply,dotProduct,Matrix.row,Matrix.map_apply,matrix,Matrix.of_apply,
    map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,sum_range_succ]
  have hz (k : J) : atom p s (τ k) j i = 0 := by
    rw [atom,ite_eq_right (by have := (τ k).1.isLt; omega)]
  simp only [hz,map_zero,mul_zero,zero_mul,sum_const_zero,add_zero]
  rw [Finset.sum_range]
  refine sum_congr rfl fun a _ => ?_
  simp only [assemble,Fintype.linearCombination_apply,Function.comp_apply,liftAtom,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,map_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem matrix_zero (B : Finset (ZMod p)) (τ : J → Tag (Fin m) j E)
    (h : j ≤ R) (hj : j ≤ M) (y : Tail (m+1) R → Rat p)
    (hy : ∀ i, j ≤ size i → y i = 0)
    (hz : ∀ v : Fin (m+1) → ZMod p, (∀ t, v t ∈ B) →
      ∑ i, y i * embed p (denom v M (coords i)) = 0)
    {v : J → Rat p} (he : assemble p s τ v = trim m h y) :
    (matrix B τ s).map (embed p) *ᵥ v = 0 := by
  funext z
  let u := z.1.val
  let w := fun t => (z.2 t).val
  let w' := place u w
  have hw : ∀ t, w' t ∈ B := by
    intro t
    cases t using Fin.cases
    · exact z.1.property
    · rename_i t
      exact (z.2 t).property
  rw [assemblage,he,Finset.sum_comm,← Fintype.sum_prod_type']
  let c := (∏ t, node (w' t))^(M-j)
  have hc : embed p c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (pow_ne_zero _ (prod_ne_zero_iff.mpr fun t _ => X_sub_C_ne_zero _))
  apply mul_right_cancel₀ hc
  rw [Pi.zero_apply,zero_mul,Finset.sum_mul]
  refine Eq.trans (Fintype.sum_of_injective (joinIndex h) (join_inj h) _ _ ?_ ?_) (hz w' hw)
  · intro i hi
    rw [hy i (le_of_not_gt fun h' => hi (join_cover h i h')),zero_mul]
  · intro i
    rw [trim_eq h y hy i, mul_assoc,← map_mul,← join_denom h i]
    have ha (t) : coords (joinIndex h i) t ≤ j := by
      cases t using Fin.cases <;> simp [coords,joinIndex]
    change y _ * embed p (denom w' j _ * (∏ t, node (w' t))^(M-j)) = _
    rw [denom_factor w' _ ha,Nat.add_sub_of_le hj]
end
end Paley.Growing

import PaleyRows

/-! The normalized two-variable space in Section 4. We select the basis
over F_p before extending scalars to F_p[T]. -/
namespace Paley.Norm
open Polynomial Finset Module
variable {p s b R P a : ℕ} [Fact p.Prime]
abbrev Arr (p : ℕ) := ℕ → ℕ → (ZMod p)[X]
abbrev Tags (R b : ℕ) := Fin R × Fin (b+1)

/-- A single monomial of the index polynomial on a prescribed layer. -/
def mon (p s : ℕ) (l : Tags R b) (i j : ℕ) : ZMod p :=
  if i+j = l.1.val then ↑(s.choose j) * (↑(s.choose i) * (j : ZMod p)^l.2.val) else 0

noncomputable def col (p s : ℕ) (l : Tags R b) : Arr p :=
  fun i j => C (mon p s l i j)

noncomputable def space (p s R b : ℕ) :=
  Submodule.span (ZMod p)[X] (Set.range (col (R := R) (b := b) p s))

theorem lift_indep {I : Type*} [Fintype I] (f : I → ℕ → ℕ → ZMod p)
    (h : LinearIndependent (ZMod p) f) :
    LinearIndependent (ZMod p)[X] (fun x i j => C (f x i j)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw x
  ext k
  rw [coeff_zero]
  apply Fintype.linearIndependent_iff.mp h (fun y => (w y).coeff k) _ x
  funext i j
  have he := congrArg (fun z : Arr p => (z i j).coeff k) hw
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    finsetSum_coeff,coeff_mul_C,coeff_zero] using he

theorem select_basis (p s R b : ℕ) [Fact p.Prime] :
    ∃ a ≤ R*(b+1), ∃ tag : Fin a → Tags R b,
      LinearIndependent (ZMod p)[X] (col p s ∘ tag) ∧
      space p s R b = Submodule.span (ZMod p)[X] (Set.range (col p s ∘ tag)) := by
  classical
  let f := mon (R := R) (b := b) p s
  obtain ⟨S,hS,hspan,hi⟩ := exists_linearIndependent (ZMod p) (Set.range f)
  let _ := ((Set.finite_range f).subset hS).fintype
  let e := (Fintype.equivFin ↥S).symm
  choose tag ht using (fun i => hS (e i).property)
  have he : f ∘ tag = Subtype.val ∘ e := funext ht
  have hh : LinearIndependent (ZMod p) (f ∘ tag) := he.symm ▸ hi.comp e e.injective
  have hr : Set.range (f ∘ tag) = S := by
    rw [he,Set.range_comp,e.surjective.range_eq]
    exact Set.image_univ.trans Subtype.range_coe
  have hc := (Fintype.card_le_of_injective (Set.inclusion hS)
    (Set.inclusion_injective hS)).trans (Fintype.card_range_le f)
  refine ⟨_, by simpa [Tags] using hc,tag,lift_indep _ hh,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)
      (v := f ∘ tag)).mp (show f l ∈ Submodule.span _ (Set.range (f ∘ tag)) by
        rw [hr,hspan]; exact Submodule.subset_span ⟨l,rfl⟩)
    apply (Submodule.mem_span_range_iff_exists_fun (ZMod p)[X]).mpr
    refine ⟨fun i => C (u i),?_⟩
    funext i j
    have hh := congrArg (fun g : ℕ → ℕ → ZMod p => C (g i j)) hu
    simpa only [col,f,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,map_sum,map_mul] using hh
  · exact Submodule.span_mono (Set.range_comp_subset_range _ _)

noncomputable def combine (s : ℕ) (tag : Fin a → Tags R b) :
    (Fin a → (ZMod p)[X]) →ₗ[(ZMod p)[X]] Arr p :=
  Fintype.linearCombination _ (col p s ∘ tag)

theorem combine_apply (tag : Fin a → Tags R b) (x : Fin a → (ZMod p)[X]) (i j : ℕ) :
    combine s tag x i j = ∑ l, x l * C (mon p s (tag l) i j) := by
  simp only [combine,Fintype.linearCombination_apply,col,Function.comp_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem combine_above (tag : Fin a → Tags R b) (x : Fin a → (ZMod p)[X])
    {i j : ℕ} (h : R ≤ i+j) : combine s tag x i j = 0 := by
  rw [combine_apply]
  refine sum_eq_zero fun l _ => ?_
  have := (tag l).1.isLt
  simp [mon,show i+j ≠ (tag l).1.val by omega]

/-- Recover the normalized layer polynomial with bounds in both variables. -/
theorem combine_layers (tag : Fin a → Tags R b) (x : Fin a → (ZMod p)[X])
    (hx : ∀ i, (x i).natDegree ≤ P) :
    ∃ g : ℕ → (ZMod p)[X][X],
      (∀ l, (g l).natDegree ≤ b) ∧ (∀ l k, ((g l).coeff k).natDegree ≤ P) ∧
      (∀ i j, combine s tag x i j =
        ↑(s.choose j) * (↑(s.choose i) * (g (i+j)).eval (j : (ZMod p)[X]))) := by
  let g := fun l => ∑ u : Fin a, if l = (tag u).1.val then
    C (x u) * X^(tag u).2.val else 0
  refine ⟨g,?_,?_,?_⟩
  · intro l
    apply natDegree_sum_le_of_forall_le
    intro u _
    split
    · apply natDegree_mul_le.trans
      rw [natDegree_C,natDegree_X_pow,zero_add]
      exact Nat.le_of_lt_succ (tag u).2.isLt
    · simp
  · intro l k
    unfold g
    rw [finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro u _
    split
    · rw [coeff_C_mul_X_pow]
      split
      · exact hx u
      · simp
    · simp
  · intro i j
    rw [combine_apply]
    unfold g
    simp only [eval_finsetSum,mul_sum]
    apply sum_congr rfl
    intro u _
    by_cases h : i+j = (tag u).1.val
    · simp only [mon,h,ite_true,map_mul,map_pow,map_natCast,eval_mul,eval_C,eval_pow,eval_X]
      ring
    · simp [mon,h]
end Paley.Norm

import PaleyThirteen

/-! Remove padding and express the smaller coefficient space with the
first index split off, as required to apply the matrix estimate again. -/
namespace Paley.Growing
open Finset Module Polynomial
noncomputable section
variable {p s R M j E m : ℕ} [Fact p.Prime] {K : Type*} [Field K]

abbrev Tail (m j : ℕ) := Box (Fin m) j

def joinIndex (h : j ≤ R) (z : Fin j × Tail m j) : Tail (m+1) R :=
  Fin.cons (α := fun _ => Fin R) (Fin.castLE h z.1) (fun t => Fin.castLE h (z.2 t))

theorem join_inj (h : j ≤ R) :
    Function.Injective (joinIndex (m := m) h) := by
  intro x y he
  apply Prod.ext
  · have := congrFun he 0
    simp only [joinIndex,Fin.cons_zero] at this
    exact Fin.castLE_injective h this
  · funext i
    have := congrFun he i.succ
    simp only [joinIndex,Fin.cons_succ] at this
    exact Fin.castLE_injective h this

theorem join_size (h : j ≤ R) (z : Fin j × Tail m j) :
    size (joinIndex h z) = z.1.val + size z.2 := by
  unfold size total
  rw [Fin.sum_univ_succ]
  simp only [coords,joinIndex,Fin.cons_zero,Fin.cons_succ,Fin.val_castLE]

theorem join_cover (h : j ≤ R) (y : Tail (m+1) R) (hy : size y < j) :
    ∃ z : Fin j × Tail m j, joinIndex h z = y := by
  have he (t) : (y t).val < j := (total_le coords y t).trans_lt hy
  refine ⟨(⟨_,he 0⟩,fun t => ⟨_,he t.succ⟩),?_⟩
  funext i
  cases i using Fin.cases <;> simp [joinIndex]

def trim (m : ℕ) (h : j ≤ R) :
    (Tail (m+1) R → K) →ₗ[K] (ℕ → Tail m j → K) :=
  LinearMap.pi fun a => LinearMap.pi fun i =>
    if ha : a < j then
      if a+size i < j then LinearMap.proj (joinIndex h (⟨a,ha⟩,i)) else 0
    else 0

theorem trim_eq (h : j ≤ R) (y : Tail (m+1) R → K)
    (hy : ∀ i, j ≤ size i → y i = 0) (z : Fin j × Tail m j) :
    trim m h y z.1.val z.2 = y (joinIndex h z) := by
  simp only [trim,LinearMap.pi_apply,dite_eq_left z.1.isLt]
  split
  · rfl
  · rename_i h'
    rw [hy _ (by rw [join_size]; omega)]
    rfl

theorem trim_zero (h : j ≤ R) (y : Tail (m+1) R → K)
    (hy : ∀ i, j ≤ size i → y i = 0) (hz : trim m h y = 0) : y = 0 := by
  funext i
  by_cases hi : size i < j
  · obtain ⟨z,rfl⟩ := join_cover h i hi
    rw [← trim_eq h y hy z,hz]; rfl
  exact hy _ (le_of_not_gt hi)

theorem small_support {y : Tail (m+1) R → ZMod p}
    (hy : y ∈ smallSpace p s R M E (Fin (m+1))) :
    ∀ i, M ≤ size i → y i = 0 := by
  unfold smallSpace at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t,rfl⟩ := hy
    intro i hi
    simp only [smallAtom,ite_eq_right (by have := t.1.isLt; omega : size i ≠ t.1.val)]
  | zero => exact fun _ _ => rfl
  | add _ _ _ _ hf hg => exact fun i hi => by rw [Pi.add_apply,hf i hi,hg i hi,add_zero]
  | smul a _ _ hf => exact fun i hi => by rw [Pi.smul_apply,hf i hi,smul_zero]

theorem trim_space (h : j ≤ R) {y : Tail (m+1) R → ZMod p}
    (hy : y ∈ smallSpace p s R M E (Fin (m+1))) :
    trim m h y ∈ largeSpace p s j E (Fin m) := by
  unfold smallSpace at hy
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul a _ _ hf => rw [map_smul]; exact Submodule.smul_mem _ _ hf
  | mem y hy =>
    obtain ⟨t,rfl⟩ := hy
    by_cases ht : t.1.val < j
    · let u : Tag (Fin m) j E := (⟨_,ht⟩,t.2 0,fun k => t.2 k.succ)
      have he : trim m h (smallAtom p s R t) = atom p s u := by
        funext a i
        simp only [trim,LinearMap.pi_apply,atom,u]
        split
        · split
          · simp only [LinearMap.proj_apply,smallAtom,join_size]
            split
            · unfold bin powers
              rw [Fin.prod_univ_succ,Fin.prod_univ_succ (f := fun k =>
                ((joinIndex h (⟨a,by omega⟩,i) k).val : ZMod p)^(t.2 k).val)]
              simp only [joinIndex,Fin.cons_zero,Fin.cons_succ,Fin.val_castLE]
              ring
            · rfl
          · rw [ite_eq_right (by omega : a+size i ≠ t.1.val)]; rfl
        · rw [ite_eq_right (by omega : a+size i ≠ t.1.val)]; rfl
      rw [he]
      exact Submodule.subset_span ⟨u,rfl⟩
    · have he : trim m h (smallAtom p s R t) = 0 := by
        funext a i
        simp only [trim,LinearMap.pi_apply]
        split
        · split
          · simp only [LinearMap.proj_apply,smallAtom,join_size,ite_eq_right
              (by omega : a+size i ≠ t.1.val)]
            rfl
          · rfl
        · rfl
      rw [he]; exact Submodule.zero_mem _

theorem dim_trim (h : M ≤ R) :
    smallerDim p s R M E (Fin (m+1)) ≤ dimension p s M E (Fin m) := by
  let U := smallSpace p s R M E (Fin (m+1))
  let W := largeSpace p s M E (Fin m)
  have _ : FiniteDimensional (ZMod p) W :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  let f : U →ₗ[ZMod p] W := ((trim m h).comp U.subtype).codRestrict W
    fun y => trim_space h y.property
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    exact fun y hy => Subtype.ext (trim_zero h y.val (small_support y.property)
      (congrArg Subtype.val hy))
  exact LinearMap.finrank_le_finrank_of_injective hi
end
end Paley.Growing

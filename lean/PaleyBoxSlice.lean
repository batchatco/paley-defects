import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-! Finite slicing for the lattice box in Section 7, equation (14). -/
namespace Paley.Box
open Finset

/-- Shift slices strictly to the right of t by r. The newly available
coordinates t+1 through t+r each receive a copy of slice t. -/
theorem place {S U : Finset ℕ} {r t : ℕ} (ht : t ∈ S) (f g : ℕ → ℕ)
    (h : ∀ i ∈ S, ∀ j, i ≤ j → j ≤ i+r → j ∈ U ∧ f i ≤ g j) :
    (∑ i ∈ S, f i) + r * f t ≤ ∑ j ∈ U, g j := by
  let e (i : ℕ) := if i ≤ t then i else i+r
  have he (i : ℕ) : i ≤ e i ∧ e i ≤ i+r := by unfold e; split <;> omega
  have hi : Function.Injective e := by
    intro i j hij
    unfold e at hij
    split_ifs at hij <;> omega
  have hd : Disjoint (S.image e) (Ioc t (t+r)) := by
    rw [disjoint_left]
    intro j hj hmem
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    have hh := mem_Ioc.mp hmem
    unfold e at hh
    split at hh <;> omega
  have hu : S.image e ∪ Ioc t (t+r) ⊆ U := by
    intro j hj
    rcases mem_union.mp hj with hj|hj
    · obtain ⟨i,hi',rfl⟩ := mem_image.mp hj
      exact (h i hi' _ (he i).1 (he i).2).1
    · exact (h t ht _ (mem_Ioc.mp hj).1.le (mem_Ioc.mp hj).2).1
  refine le_trans ?_ (sum_le_sum_of_subset hu)
  rw [sum_union hd, sum_image hi.injOn]
  refine Nat.add_le_add (sum_le_sum fun i hi' => (h i hi' _ (he i).1 (he i).2).2) ?_
  have hb : (∑ _j ∈ Ioc t (t+r), f t) = r * f t := by simp
  rw [← hb]
  exact sum_le_sum fun j hj => (h t ht _ (mem_Ioc.mp hj).1.le (mem_Ioc.mp hj).2).2

/-- Here F i is the expansion of the ith fiber in all remaining
coordinates. T contains those expansions at all allowed shifts. -/
theorem slice_bound {α : Type*} {S : Finset ℕ} {r t : ℕ} (ht : t ∈ S)
    (F : ℕ → Finset α) (T : Finset (ℕ × α))
    (h : ∀ i ∈ S, ∀ j, i ≤ j → j ≤ i+r → ∀ y ∈ F i, (j,y) ∈ T) :
    (∑ i ∈ S, (F i).card) + r * (F t).card ≤ T.card := by
  let U := S.biUnion fun i => Icc i (i+r)
  let g (j : ℕ) := (T.filter fun z => z.1 = j).card
  have hg : (∑ j ∈ U, g j) ≤ T.card := by
    unfold g
    rw [sum_card_fiberwise_eq_card_filter T U Prod.fst]
    exact card_filter_le _ _
  refine le_trans (place ht (fun i => (F i).card) g ?_) hg
  intro i hi j hij hji
  refine ⟨mem_biUnion.mpr ⟨i,hi,mem_Icc.mpr ⟨hij,hji⟩⟩,?_⟩
  exact card_le_card_of_injOn (fun y => (j,y))
    (fun y hy => mem_filter.mpr ⟨h i hi j hij hji y hy,rfl⟩)
    (fun _ _ _ _ hy => congrArg Prod.snd hy)

end Paley.Box

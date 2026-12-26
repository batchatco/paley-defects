import PaleyAgreement

/-! Only E^d leading positions can be lost to the polynomial image. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

open Module
variable {B : Finset (ZMod p)} {L : ℕ} {S : Finset (V d)}

theorem test_sum {J : Type*} [Fintype J] (x : J → Arr p d) (c : J → (ZMod p)[X])
    (v : Fin d → ZMod p) :
    test R v (∑ i, c i • x i) = ∑ i, c i * test R v (x i) := by
  simp only [test,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,
    mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem lead_sum (f : S → Arr p d) (hl : ∀ i, lead (f i) i.val)
    (c : S → (ZMod p)[X]) (i : S) (hi : c i ≠ 0)
    (hm : ∀ j, c j ≠ 0 → toLex j.val ≤ toLex i.val) :
    lead (∑ j, c j • f j) i.val := by
  constructor
  · simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact mul_ne_zero hi (hl i).1
    intro j _ hji
    by_contra hn
    obtain ⟨hc,hf⟩ := mul_ne_zero_iff.mp hn
    exact hji (Subtype.ext (toLex_inj.mp (le_antisymm (hm j hc) ((hl j).2 _ hf))))
  intro a ha
  by_contra h
  apply ha
  rw [Finset.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [Pi.smul_apply,smul_eq_mul]
  by_contra hn
  obtain ⟨hc,hf⟩ := mul_ne_zero_iff.mp hn
  exact h (((hl j).2 _ hf).trans (hm j hc))

def represent (p d E : ℕ) [Fact p.Prime] :=
  Fintype.linearCombination (ZMod p)[X] (term (d := d) (E := E) p)

theorem image_bound (hS : ∀ a ∈ S, ∃ f, agree B s E R L f ∧ lead f a)
    (hn : ∀ a ∈ S, a ∉ pivots B s E R d) : S.card ≤ E^d := by
  have h (i : S) : ∃ f : Arr p d, ∃ y : Tail d E → (ZMod p)[X],
      f ∈ space p d s E R ∧ lead f i.val ∧
      ∀ v : Fin d → ZMod p, (∀ j, v j ∈ B) →
      test R v f = nodes v ^ L * represent p d E y v := by
    obtain ⟨f,⟨hf,g,hg,hz⟩,hl⟩ := hS i i.property
    obtain ⟨y,hy⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)[X]).mp hg
    exact ⟨f,y,hf,hl,by rw [represent,Fintype.linearCombination_apply,hy]; exact hz⟩
  choose f y hf hl hz using h
  have hi : LinearIndependent (ZMod p)[X] y := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he j
    by_contra hj
    let T := univ.filter fun i => c i ≠ 0
    obtain ⟨i,hi,hm⟩ := exists_max_image T (fun i : S => toLex i.val)
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    apply hn i i.property
    refine pivot_iff.mpr ⟨_,⟨?_,?_⟩,lead_sum f hl c i (mem_filter.mp hi).2
      (fun k hk => hm k (mem_filter.mpr ⟨mem_univ _,hk⟩))⟩
    · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hf k)
    intro v hv
    have hv' := congrFun (congrArg (represent p d E) he) v
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_zero,
      Pi.zero_apply] at hv'
    rw [test_sum]
    simp_rw [fun k => hz k v hv,mul_left_comm (c _) (nodes v ^ L)]
    rw [← mul_sum,hv',mul_zero]
  have hc := hi.fintype_card_le_finrank
  simpa only [finrank_pi,Fintype.card_coe,Tail,Growing.Box,Fintype.card_fun,Fintype.card_fin] using hc

theorem agreement_rank {S : Finset (V (m+1))}
    (hs : ∀ a ∈ S, ∃ f, agree B s E R L f ∧ lead f a) :
    S.card ≤ muDim B s E (m+1) R + E^(m+1) := by
  let P := pivots B s E R (m+1)
  have he := image_bound (S := S \ P) (fun a ha => hs a (mem_sdiff.mp ha).1)
    (fun _ ha => (mem_sdiff.mp ha).2)
  rw [← pivot_card]
  exact (card_le_card (show S ⊆ P ∪ (S \ P) by
    intro a ha; by_cases h : a ∈ P <;> simp [h,ha])).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left he _))

end
end Paley.Raise

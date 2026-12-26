import PaleyRaiseRestrict

/-! Distinct leading exponents give independent vectors over the fraction field. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

open Module
variable {B : Finset (ZMod p)}

theorem lead_independent (S : Finset (V d)) (f : S → Arr p d)
    (hl : ∀ i, lead (f i) i.val) (hc : S ⊆ cube d R) :
    LinearIndependent (Rat p) (fun i => restrictV R (f i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c he i
  by_contra hn
  let T := univ.filter fun j => c j ≠ 0
  obtain ⟨j,hj,hmax⟩ := exists_max_image T (fun t : S => toLex t.val)
    ⟨i,mem_filter.mpr ⟨mem_univ i,hn⟩⟩
  obtain ⟨z,hz⟩ := cube_cover (hc j.property)
  have h := congrFun he z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,restrictV, hz,Pi.zero_apply] at h
  rw [sum_eq_single_of_mem j (mem_univ _)] at h
  · exact (mul_ne_zero (mem_filter.mp hj).2
      ((map_ne_zero_iff (embed p) (IsFractionRing.injective _ _)).mpr (hl j).1)) h
  intro k _ hkj
  by_cases hk : c k = 0
  · rw [hk,zero_mul]
  have hz' : f k j.val = 0 := by
    by_contra hne
    apply hkj
    apply Subtype.ext
    exact toLex_inj.mp (le_antisymm (hmax k (mem_filter.mpr ⟨mem_univ _,hk⟩)) ((hl k).2 _ hne))
  rw [hz',map_zero,mul_zero]

theorem pivots_le (B : Finset (ZMod p)) :
    (pivots B s E R (m+1)).card ≤ muDim B s E (m+1) R := by
  let S := pivots B s E R (m+1)
  have he (i : S) := pivot_iff.mp i.property
  choose f hf hl using he
  let W := below (kernel B coords R (smallSpace p s R R E (Fin (m+1)))) (total coords) R
  let g : S → W := fun i => ⟨_,restrict_solution (hf i)⟩
  have hi : LinearIndependent (Rat p) g :=
    LinearIndependent.of_comp W.subtype (lead_independent S f hl fun x hx => by
      obtain ⟨y,hy,hL⟩ := pivot_iff.mp hx
      exact (space_short hy.1).inside x hL.1)
  have h := hi.fintype_card_le_finrank
  rw [Fintype.card_coe] at h
  exact h.trans (mu_trim B (le_refl R) (le_refl R))

end
end Paley.Raise

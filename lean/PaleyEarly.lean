import PaleyFiltered
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Early slices in (13). After eliminating the first variable, the degree
in each remaining variable is at most b. The product of the slice equations
uses one degree in every variable per slice. -/
namespace Paley.Growing
open MvPolynomial Finset Module
noncomputable section
variable {σ F : Type*} [Fintype σ] [Field F]

def plane (σ : Type*) [Fintype σ] (a : F) : MvPolynomial σ F :=
  (∑ i, X i) - C a

theorem degree_plane (a : F) (i : σ) : degreeOf i (plane σ a) = 1 := by
  classical
  have h : degreeOf i (∑ j ∈ univ.erase i, (X j : MvPolynomial σ F)) ≤ 0 := by
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj => ?_)
    rw [degreeOf_X_of_ne (Ne.symm (mem_erase.mp hj).1)]
  unfold plane
  rw [← sum_erase_add univ _ (mem_univ i),add_comm,add_sub_assoc,
    degreeOf_add_eq_of_degreeOf_lt,degreeOf_X_self]
  rw [degreeOf_X_self]
  exact lt_of_le_of_lt ((degreeOf_sub_le _ _ _).trans (max_le h (degreeOf_C a i).le))
    Nat.zero_lt_one

theorem plane_ne (i : σ) (a : F) : plane σ a ≠ 0 := by
  intro h
  have he := degree_plane a i
  rw [h,degreeOf_zero] at he
  contradiction

/-- Replace yᵢ by a minus the sum of the other variables. -/
def onPlane [DecidableEq σ] (i : σ) (a : F) :
    MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  aeval fun j => if j = i then X j - plane σ a else X j

variable [DecidableEq σ]

theorem onPlane_plane (i : σ) (a c : F) :
    onPlane i a (plane σ c) = C (a-c) := by
  have ht (j : σ) : onPlane i a (X j) = X j - if j = i then plane σ a else 0 := by
    rw [onPlane,aeval_X]
    split <;> simp
  have hc : onPlane i a (C c) = C c := aeval_C _ _
  unfold plane
  rw [map_sub,map_sum,hc]
  simp_rw [ht]
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ i),plane,map_sub]
  abel

theorem plane_dvd_diff (i : σ) (a : F) (f : MvPolynomial σ F) :
    plane σ a ∣ f - onPlane i a f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [show onPlane i a (C c) = C c from aeval_C _ _,sub_self]
    exact dvd_zero _
  | add f g hf hg =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f j hf =>
    have he : plane σ a ∣ X j - onPlane i a (X j) := by
      rw [onPlane,aeval_X]
      split <;> simp
    rw [map_mul,show f*X j - onPlane i a f*onPlane i a (X j) =
      (f-onPlane i a f)*X j + onPlane i a f*(X j-onPlane i a (X j)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right he _)

def factors (σ : Type*) [Fintype σ] (S : Finset F) := ∏ a ∈ S, plane σ a

theorem factors_dvd (i : σ) (S : Finset F) (f : MvPolynomial σ F)
    (h : ∀ a ∈ S, onPlane i a f = 0) : factors σ S ∣ f := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp [factors]
  | @insert a S ha ih =>
    have h1 := plane_dvd_diff i a f
    rw [h a (mem_insert_self _ _),sub_zero] at h1
    obtain ⟨g,rfl⟩ := h1
    have hs (c : F) (hc : c ∈ S) : onPlane i c g = 0 := by
      have he := h c (mem_insert_of_mem hc)
      rw [map_mul,onPlane_plane] at he
      exact (mul_eq_zero.mp he).resolve_left (by
        intro hz
        have hca := sub_eq_zero.mp (C_injective σ F (hz.trans (map_zero _).symm))
        exact ha (hca ▸ hc))
    rw [factors,prod_insert ha]
    exact mul_dvd_mul (dvd_refl _) (ih g hs)

def boxMon (F : Type*) [Field F] {d : ℕ} (a : σ → Fin d) : MvPolynomial σ F :=
  monomial (Finsupp.equivFunOnFinite.symm (fun i => (a i).val)) 1

def invisible (σ : Type*) [Fintype σ] (S : Finset F) (b : ℕ) :=
  Submodule.span F (Set.range (fun a : σ → Fin (b+1-S.card) => factors σ S * boxMon F a))

theorem invisible_mem (i : σ) (S : Finset F) {b : ℕ} (f : MvPolynomial σ F)
    (hd : ∀ j, degreeOf j f ≤ b) (hz : ∀ a ∈ S, onPlane i a f = 0) :
    f ∈ invisible σ S b := by
  classical
  obtain ⟨g,rfl⟩ := factors_dvd i S f hz
  by_cases hg : g = 0
  · rw [hg,mul_zero]; exact Submodule.zero_mem _
  have hf : factors σ S ≠ 0 := prod_ne_zero_iff.mpr fun a _ => plane_ne i a
  have he (j : σ) : degreeOf j (factors σ S) = S.card := by
    rw [factors,degreeOf_prod_eq _ _ (fun a _ => plane_ne i a)]
    simp [degree_plane]
  rw [g.as_sum,Finset.mul_sum]
  apply Submodule.sum_mem
  intro m hm
  have hl (j : σ) : m j < b+1-S.card := by
    have h := hd j
    rw [degreeOf_mul_eq hf hg,he] at h
    have := (degreeOf_le_iff.mp (le_refl (degreeOf j g))) m hm
    omega
  let a : σ → Fin (b+1-S.card) := fun j => ⟨m j,hl j⟩
  have hm' : factors σ S * boxMon F a ∈ invisible σ S b :=
    Submodule.subset_span ⟨a,rfl⟩
  have h := Submodule.smul_mem (invisible σ S b) (g.coeff m) hm'
  rw [MvPolynomial.smul_eq_C_mul,mul_left_comm,boxMon,C_mul_monomial,mul_one] at h
  have hma : Finsupp.equivFunOnFinite.symm (fun j => (a j).val) = m :=
    Finsupp.equivFunOnFinite.symm_apply_apply m
  rwa [hma] at h

omit [DecidableEq σ] in
theorem invisible_dim (σ : Type*) [Fintype σ] (S : Finset F) (b : ℕ) :
    finrank F (invisible σ S b) ≤ (b+1-S.card)^Fintype.card σ := by
  classical
  rw [← Fintype.card_fin (b+1-S.card),← Fintype.card_fun]
  exact finrank_range_le_card (R := F)
    (fun a : σ → Fin (b+1-S.card) => factors σ S * boxMon F a)
end
end Paley.Growing

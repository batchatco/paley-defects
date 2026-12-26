import PaleyGenerators

/-! Polynomial linear combinations of the normalized generators. -/
namespace Paley.Growing
open Finset Polynomial Module
noncomputable section
variable {p s R E P M : ℕ} [Fact p.Prime] {σ J V : Type*} [Fintype σ] [Fintype J]
  [AddCommGroup V] [Module (ZMod p) V]

def mix (s : ℕ) (τ : J → Tag σ R E) (w : J → V →ₗ[ZMod p] (ZMod p)[X]) :
    Coeff p V (Box σ R) :=
  fun a i => ∑ j, (LinearMap.mulRight (ZMod p) (C (atom p s (τ j) a i))).comp (w j)

def form (P : ℕ) (τ : J → Tag σ R E) (w : J → V →ₗ[ZMod p] (ZMod p)[X]) :
    Forms p P V σ :=
  fun q t => ∑ j, ((lcoeff _ t.val).comp (w j)).smulRight
    (if q = (τ j).1.val then shape p (τ j) else 0)

variable (τ : J → Tag σ R E) (w : J → V →ₗ[ZMod p] (ZMod p)[X])

theorem mix_apply (s : ℕ) (a : ℕ) (i : Box σ R) (x : V) :
    mix s τ w a i x = ∑ j, w j x * C (atom p s (τ j) a i) := by
  simp only [mix,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulRight_apply]

theorem mix_high (x : V) (i : Box σ R) (a : ℕ) (ha : R ≤ a+size i) :
    mix s τ w a i x = 0 := by
  rw [mix_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [atom,ite_eq_right (by have := (τ j).1.isLt; omega),map_zero,mul_zero]

theorem mix_small (s M : ℕ) (x : V) (a t : ℕ) :
    (fun i => if size i < M then (mix s τ w a i x).coeff t else 0) ∈
      smallSpace p s R M E σ := by
  have he : (fun i => if size i < M then (mix s τ w a i x).coeff t else 0) =
      ∑ j, (w j x).coeff t • (fun i => if size i < M then atom p s (τ j) a i else 0) := by
    funext i
    by_cases h : size i < M <;>
      simp [h,Finset.sum_apply,mix_apply,finsetSum_coeff,coeff_mul_C]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (atom_small s M (τ j) a)

theorem mix_normal (s : ℕ) (x : V) (hd : ∀ j, (w j x).natDegree ≤ P)
    (a : ℕ) (i : Box σ R) :
    mix s τ w a i x = multi p s (coords i) * (↑(s.choose a) *
      layerValue (fun t => form P τ w (a+size i) t x) (coords i)) := by
  have hm : multi p s (coords i) = C (bin p s i) := by
    simp only [multi,bin,map_prod,map_natCast,coords]
  rw [hm,← map_natCast C (s.choose a),← mul_assoc,← map_mul]
  ext k
  rw [mix_apply,finsetSum_coeff,coeff_C_mul]
  by_cases hk : k ≤ P
  · let t : Fin (P+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    rw [show k = t.val from rfl,layer_coeff]
    simp only [form,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,
      lcoeff_apply,MvPolynomial.smul_eq_C_mul,map_sum,map_mul,MvPolynomial.eval_C,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_mul_C,atom_eval]
    unfold coords
    ring
  rw [coeff_eq_zero_of_natDegree_lt ((layer_degree _ _).trans_lt (lt_of_not_ge hk)),mul_zero]
  refine sum_eq_zero fun j _ => ?_
  rw [coeff_mul_C,coeff_eq_zero_of_natDegree_lt ((hd j).trans_lt (lt_of_not_ge hk)),zero_mul]

theorem form_degree (q : ℕ) (t : Fin (P+1)) (x : V) (i : σ) :
    (form P τ w q t x).degreeOf i ≤ 2*E-2 := by
  simp only [form,LinearMap.sum_apply,LinearMap.smulRight_apply,MvPolynomial.smul_eq_C_mul]
  apply (MvPolynomial.degreeOf_sum_le _ _ _).trans
  refine Finset.sup_le fun j _ => ?_
  apply (MvPolynomial.degreeOf_mul_le _ _ _).trans
  rw [MvPolynomial.degreeOf_C,zero_add]
  split
  · exact shape_degree _ _
  simp

variable [DecidableEq σ]

theorem form_slice (q : ℕ) (t : Fin (P+1)) (x : V) (d : σ) :
    sliceDegree d (2*E-2) (form P τ w q t x) := by
  intro a i
  simp only [form,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,
    MvPolynomial.smul_eq_C_mul,map_mul,show ∀ c, onPlane d a (MvPolynomial.C c) = MvPolynomial.C c from fun c => MvPolynomial.aeval_C _ c]
  apply (MvPolynomial.degreeOf_sum_le _ _ _).trans
  refine Finset.sup_le fun j _ => ?_
  apply (MvPolynomial.degreeOf_mul_le _ _ _).trans
  rw [MvPolynomial.degreeOf_C,zero_add]
  split
  · exact shape_slice (p := p) (τ j) d a i
  simp

theorem highest (s : ℕ) {x : V} (hne : ∃ a i, mix s τ w a i x ≠ 0) :
    ∃ q < R, (∃ i a, a+total coords i = q ∧ mix s τ w a i x ≠ 0) ∧
      x ∈ initialSpace (mix s τ w) coords (q+1) := by
  classical
  let S := (range R).filter fun q => ∃ i a, a+size i = q ∧ mix s τ w a i x ≠ 0
  have hn : S.Nonempty := by
    obtain ⟨a,i,h⟩ := hne
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge fun ha =>
      h (mix_high τ w x i a ha)),i,a,rfl,h⟩⟩
  have hm := mem_filter.mp (max'_mem S hn)
  refine ⟨_,mem_range.mp hm.1,hm.2,fun i a ha => ?_⟩
  by_contra he
  have hh : a + size i ∈ S := mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge fun hl =>
    he (mix_high τ w x i a hl)),i,a,rfl,he⟩
  exact (not_lt.mpr (le_max' S _ hh)) ha
end
end Paley.Growing

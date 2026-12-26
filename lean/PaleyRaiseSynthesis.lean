import PaleyRaiseRank

/-! Convert polynomial vectors for the original matrix into grid witnesses. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

open Matrix
variable {J : Type*} [Fintype J] {B : Finset (ZMod p)}

def exponent (t : Tag (Fin m) R E) : Fin (m+1) → Fin E :=
  Fin.cons t.2.1 t.2.2

def gen (p s : ℕ) [Fact p.Prime] (t : Tag (Fin m) R E) : Arr p (m+1) :=
  layer s t.1.val (fun i => X^(exponent t i).val)

def glue (a : ℕ) (i : Tail m R) : V (m+1) := Fin.cons a (coords i)

theorem gen_eq (s : ℕ) (t : Tag (Fin m) R E) (a : ℕ) (i : Tail m R) :
    gen p s t (glue a i) = C (atom p s t a i) := by
  have hw : wt (glue a i) = a+size i := by
    rw [wt,Fin.sum_univ_succ]; simp [glue,size,total]
  rw [gen,layer,hw,atom]
  split
  · congr 1
    rw [Fin.prod_univ_succ]
    simp only [coeffAt,glue,exponent,Fin.cons_zero,Fin.cons_succ,eval_pow,
      eval_X,prod_mul_distrib,coords,bin,powers]
    ring
  rw [map_zero]

variable (τ : J → Tag (Fin m) R E)

def synth (s : ℕ) : (J → (ZMod p)[X]) →ₗ[ZMod p] Arr p (m+1) :=
  (Fintype.linearCombination (ZMod p)[X] (gen p s ∘ τ)).restrictScalars (ZMod p)

theorem synth_apply (x : J → (ZMod p)[X]) (a : V (m+1)) :
    synth τ s x a = ∑ j, x j * gen p s (τ j) a := by
  simp [synth,Fintype.linearCombination_apply,Finset.sum_apply]

theorem synth_mem (x : J → (ZMod p)[X]) :
    synth τ s x ∈ space p (m+1) s E R := by
  rw [synth,LinearMap.restrictScalars_apply,Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply layer_mem (τ j).1.isLt
  intro i
  rw [natDegree_X_pow]; exact (exponent (τ j) i).isLt

theorem synth_bound (x : J → (ZMod p)[X]) {P : ℕ} (hx : ∀ j, (x j).natDegree ≤ P)
    (a : V (m+1)) : (synth τ s x a).natDegree ≤ P := by
  rw [synth_apply]
  apply natDegree_sum_le_of_forall_le
  intro j _
  unfold gen layer
  split
  · exact natDegree_mul_le.trans (by rw [natDegree_C,add_zero]; exact hx j)
  simp

theorem synth_ne (hi : LinearIndependent (ZMod p) (atom p s ∘ τ))
    {x : J → (ZMod p)[X]} (hx : x ≠ 0) : synth τ s x ≠ 0 := by
  let w : J → (J → (ZMod p)[X]) →ₗ[ZMod p] (ZMod p)[X] := fun j => LinearMap.proj j
  obtain ⟨a,i,hne⟩ := mix_ne τ w hi (x := x) hx
  intro he
  apply hne
  rw [mix_apply]
  have h := congrFun he (glue a i)
  simp only [synth_apply,gen_eq,Pi.zero_apply] at h
  exact h

theorem test_glue (f : Arr p (m+1)) (v : Fin m → ZMod p) (u : ZMod p) :
    test R (place u v) f =
    ∑ i : Tail m R, ∑ a : Fin R, f (glue a.val i) *
      (node u ^ (R-a.val) * denom v R (coords i)) := by
  rw [test_eq,Finset.sum_comm,← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (joinIndex (le_refl R)) (join_inj _) _ _ ?_ ?_
  · intro i hi
    exfalso
    apply hi
    exact ⟨(i 0,fun j => i j.succ),by funext j; cases j using Fin.cases <;> simp [joinIndex]⟩
  · intro z
    rw [join_denom]
    have he : coords (joinIndex (le_refl R) z) = glue z.1.val z.2 := by
      funext j; cases j using Fin.cases <;> simp [coords,joinIndex,glue]
    rw [he]


theorem synth_solution (x : J → (ZMod p)[X]) (hz : matrix B τ s *ᵥ x = 0) :
    solution B s E R (synth τ s x) := by
  refine ⟨synth_mem τ x,?_⟩
  intro v hv
  let z : B × (Fin m → B) := (⟨v 0,hv 0⟩,fun j => ⟨v j.succ,hv _⟩)
  have he : place z.1.val (fun j => (z.2 j).val) = v := by
    funext j; cases j using Fin.cases <;> simp [place,z]
  rw [← he,test_glue]
  refine Eq.trans ?_ (congrFun hz z)
  simp only [synth_apply,gen_eq,mulVec_apply,dotProduct,Matrix.row,
    matrix,Matrix.of_apply,Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,sum_range_succ]
  have h0 (j : J) : atom p s (τ j) R i = 0 := by
    rw [atom,ite_eq_right (by have := (τ j).1.isLt; omega)]
  simp only [h0,map_zero,mul_zero,zero_mul,sum_const_zero,add_zero]
  rw [Finset.sum_range]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  ring

end
end Paley.Raise

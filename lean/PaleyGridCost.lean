import PaleySmallerGrid

/-! Polynomial folding into the scalar extension of a smaller layer space. -/
namespace Paley.Growing
open Finset Polynomial Module
noncomputable section
variable {p M l P : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
  {V I σ : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype I] [Fintype σ]

abbrev Rat (p : ℕ) [Fact p.Prime] := FractionRing (ZMod p)[X]
def embed (p : ℕ) [Fact p.Prime] := algebraMap (ZMod p)[X] (Rat p)

def extend (U : Submodule (ZMod p) (I → ZMod p)) :=
  Submodule.span (Rat p) (Set.range (fun u : U => fun i => embed p (C (u.val i))))

def kernel (B : Finset (ZMod p)) (α : I → σ → ℕ) (M : ℕ)
    (U : Submodule (ZMod p) (I → ZMod p)) : Submodule (Rat p) (I → Rat p) where
  carrier := {y | y ∈ extend U ∧ ∀ v : σ → ZMod p, (∀ j, v j ∈ B) →
    ∑ i, y i * embed p (denom v M (α i)) = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => by simp⟩
  add_mem' := fun hx hy => ⟨Submodule.add_mem _ hx.1 hy.1,fun v hv => by
    simp only [Pi.add_apply,add_mul,sum_add_distrib,hx.2 v hv,hy.2 v hv,add_zero]⟩
  smul_mem' := fun a _ hx => ⟨Submodule.smul_mem _ a hx.1,fun v hv => by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hx.2 v hv,mul_zero]⟩

omit [Fintype I] in
theorem in_extension {U : Submodule (ZMod p) (I → ZMod p)} {R : I → (ZMod p)[X]}
    (hc : ∀ t, (fun i => (R i).coeff t) ∈ U)
    (hd : ∀ i, (R i).natDegree ≤ P) :
    (fun i => embed p (R i)) ∈ extend U := by
  let f := fun t i => embed p (C ((R i).coeff t))
  have he : (fun i => embed p (R i)) = ∑ t ∈ range (P+1), (embed p X)^t • f t := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    conv_lhs => rw [(R i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hd i))]
    simp only [map_sum,map_mul,map_pow,f,mul_comm]
  rw [he]
  refine Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨⟨_,hc t⟩,rfl⟩

variable (C' : ℕ → I → V →ₗ[ZMod p] (ZMod p)[X]) (w : I → ℕ)
  (U : Submodule (ZMod p) (I → ZMod p))
  (ht : ∀ x i a, l < a+w i → C' a i x = 0)
  (hd : ∀ x a i, (C' a i x).natDegree ≤ P)
  (hn : ∀ x a t, (fun i => if w i < M then (C' a i x).coeff t else 0) ∈ U)

include ht hd hn in
omit [Fintype I] in
theorem normalized_rem (B : Finset (ZMod p)) (x : V) (j : ℕ) :
    (fun i => (remAt C' B M l i x).coeff j) ∈ U := by
  let L := (lcoeff (ZMod p) j).comp (modByMonicHom (base B ^ M))
  let f := fun a t i => if w i < M then (C' a i x).coeff t else 0
  have he : (fun i => (remAt C' B M l i x).coeff j) =
      ∑ a ∈ range (l+1), ∑ t ∈ range (P+1),
        L (zeta p ^ (l-a) * X^t) • f a t := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    by_cases h : w i < M
    · change L (foldAt C' l (zeta p) i x) = _
      rw [foldAt_apply,map_sum]
      refine sum_congr rfl fun a _ => ?_
      conv_lhs => rw [(C' a i x).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hd x a i))]
      rw [mul_sum,map_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_left_comm,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
      simp only [f,ite_eq_left h]
    · rw [(rem_weight C' (ht x i)).2 (le_of_not_gt h)]
      simp [f,h]
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun t _ =>
    U.smul_mem _ (hn x a t)

include ht hd hn in
theorem grid_cost [FiniteDimensional (ZMod p) V]
    (α : I → σ → ℕ) (hw : ∀ i j, α i j ≤ w i) (hm : M ≤ p)
    (grid : ∀ x, ∀ v : σ → ZMod p, (∀ j, v j ∈ B) → ∀ u ∈ B,
      ∑ i, foldAt C' l (node u) i x * denom v (M+l) (α i) = 0) :
    finrank (ZMod p) V ≤ Fintype.card σ*M*finrank (ZMod p) U +
      B.card * weight (kernel B α M U) w M +
      finrank (ZMod p) (LinearMap.ker (LinearMap.pi (remAt C' B M l))) := by
  have hc := normalized_rem C' w U ht hd hn B
  have hg := base_monic B
  have h := remainder_cost (embed p) (IsFractionRing.injective _ _) w (base B) hg.ne_zero
    M (Fintype.card σ*M) U (kernel B α M U) (remAt C' B M l) hc
    (reduce_degree hg M _) (fun i x => (rem_weight C' (ht x i)).1)
  rw [base_degree] at h
  apply h
  intro x hdeg
  constructor
  · apply in_extension (P := B.card*M) (hc x)
    intro i
    by_cases he : remAt C' B M l i x = 0
    · simp [he]
    exact ((natDegree_lt_iff_degree_lt he).mpr (hdeg i)).le.trans (Nat.sub_le _ _)
  · intro v hv
    have he := smaller_grid C' w α hw (ht x) hm v (grid x v hv) hdeg
    simpa only [map_sum,map_mul,map_zero] using congrArg (embed p) he
end
end Paley.Growing

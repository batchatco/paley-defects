import PaleyNormalize

/-! Evaluation matrix for a basis of the separate-degree space. -/
namespace Paley.Growing
open Finset Polynomial Module Matrix
noncomputable section
variable {p s R E P M N : ℕ} [Fact p.Prime] {σ J V : Type*}
  [Fintype σ] [DecidableEq σ] [Fintype J]
  [AddCommGroup V] [Module (ZMod p) V]

def largeSpace (p s R E : ℕ) [Fact p.Prime] (σ : Type*) [Fintype σ] :=
  Submodule.span (ZMod p) (Set.range (atom (σ := σ) (R := R) (E := E) p s))

def dimension (p s R E : ℕ) [Fact p.Prime] (σ : Type*) [Fintype σ] :=
  finrank (ZMod p) (largeSpace p s R E σ)

omit [DecidableEq σ] in
theorem basis_tags (p s R E : ℕ) [Fact p.Prime] (σ : Type*) [Fintype σ] :
    ∃ τ : Fin (dimension p s R E σ) → Tag σ R E,
      LinearIndependent (ZMod p) (atom p s ∘ τ) ∧
      Submodule.span (ZMod p) (Set.range (atom p s ∘ τ)) = largeSpace p s R E σ := by
  classical
  let f := atom (σ := σ) (R := R) (E := E) p s
  obtain ⟨S,hS,hspan,hi⟩ := exists_linearIndependent (ZMod p) (Set.range f)
  let _ := ((Set.finite_range f).subset hS).fintype
  have he : Fintype.card S = dimension p s R E σ := by
    unfold dimension largeSpace
    rw [← hspan,← finrank_span_eq_card hi,Subtype.range_coe]
  let e := (Fintype.equivFinOfCardEq he).symm
  choose τ hτ using (fun i => hS (e i).property)
  have hh : f ∘ τ = Subtype.val ∘ e := funext hτ
  refine ⟨τ,show LinearIndependent (ZMod p) (f ∘ τ) by rw [hh]; exact hi.comp e e.injective,?_⟩
  change Submodule.span (ZMod p) (Set.range (f ∘ τ)) = _
  rw [hh,Set.range_comp,e.surjective.range_eq,Set.image_univ,Subtype.range_coe]
  exact hspan

variable (B : Finset (ZMod p)) (τ : J → Tag σ R E)

def matrix (s : ℕ) : Matrix (B × (σ → B)) J (ZMod p)[X] :=
  Matrix.of fun z j => ∑ i : Box σ R, ∑ a ∈ range (R+1),
    node z.1.val ^ (R-a) * C (atom p s (τ j) a i) *
      denom (fun t => (z.2 t).val) R (coords i)

omit [Fintype J] in
theorem matrix_degree (s : ℕ) (z : B × (σ → B)) (j : J) :
    (matrix B τ s z j).natDegree ≤ (Fintype.card σ + 1)*R := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro a _
  refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le (denom_degree _ _)).trans ?_)
  rw [natDegree_C,natDegree_pow,node,natDegree_X_sub_C,mul_one,add_zero,add_mul,one_mul]
  omega

variable (w : J → V →ₗ[ZMod p] (ZMod p)[X])

theorem matrix_eval (s : ℕ) (x : V) (z : B × (σ → B)) :
    (matrix B τ s *ᵥ (fun j => w j x)) z =
    rect (mix s τ w) coords x z.1.val (fun t => (z.2 t).val) R R := by
  simp only [matrix,mulVec_apply,dotProduct,Matrix.row,Matrix.of_apply,rect,foldAt_apply,mix_apply,
    mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq σ] in
theorem mix_ne (hi : LinearIndependent (ZMod p) (atom p s ∘ τ))
    {x : V} (hx : (fun j => w j x) ≠ 0) :
    ∃ a i, mix s τ w a i x ≠ 0 := by
  by_contra! he
  apply hx
  funext j
  change w j x = 0
  ext t
  rw [coeff_zero]
  apply Fintype.linearIndependent_iff.mp hi (fun j => (w j x).coeff t) _ j
  funext a i
  have h := congrArg (fun z : (ZMod p)[X] => z.coeff t) (he a i)
  simpa only [mix_apply,finsetSum_coeff,coeff_mul_C,coeff_zero,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Function.comp_apply] using h

theorem normalized_system (d : σ) (hs : R ≤ s) (hp : s+N < p)
    (hb : Fintype.card σ * (2*E-2) ≤ B.card)
    (hi : LinearIndependent (ZMod p) (atom p s ∘ τ))
    (hn : ∀ x : V, x ≠ 0 → (fun j => w j x) ≠ 0)
    (hd : ∀ x j, (w j x).natDegree ≤ P)
    (hz : ∀ x, matrix B τ s *ᵥ (fun j => w j x) = 0) :
    System B (mix s τ w) coords d (form P τ w) (smallSpace p s R M E σ) s R (2*E-2) M N := by
  have hgrid (l r : ℕ) (x : V) (ht : x ∈ initialSpace (mix s τ w) coords (l+1))
      (hr : l ≤ r) (u : ZMod p) (hu : u ∈ B) (v : σ → ZMod p) (hv : ∀ j, v j ∈ B) :
      rect (mix s τ w) coords x u v l r = 0 := by
    have hR : x ∈ initialSpace (mix s τ w) coords (R+1) :=
      fun i a h => mix_high τ w x i a (Nat.le_of_succ_le h)
    apply rect_change ht hr hR
    have h := congrFun (hz x) (⟨u,hu⟩,fun j => ⟨v j,hv j⟩)
    rw [matrix_eval] at h
    exact h
  refine ⟨hp,?_,mix_small τ w s M,fun l x ht v hv u hu =>
    hgrid l (M+l) x ht (Nat.le_add_left _ _) u hu v hv⟩
  intro x hx
  obtain ⟨q,hq,htop,hinit⟩ := highest τ w s (mix_ne τ w hi (hn x hx))
  have low := grid_minimum coords_inj hinit htop (fun u hu v hv =>
    hgrid q q x hinit le_rfl u hu v hv)
  refine ⟨q,hq,hb.trans low,hq.le.trans hs,⟨coords_cover hq,?_,?_,?_⟩,htop,?_⟩
  · exact fun a i h => hinit i a h
  · exact fun a i _ => mix_normal τ w s x (hd x) a i
  · exact fun m t j => form_degree τ w m t x j
  obtain ⟨i,a,he,hne⟩ := htop
  by_contra! hz'
  apply hne
  rw [mix_normal τ w s x (hd x),show a+size i = q from he]
  have hzero (t : Fin (P+1)) : form P τ w q t x = 0 :=
    by_contra fun h => hz' t h (form_slice τ w _ _ _ d)
  simp [layerValue,hzero]
end
end Paley.Growing

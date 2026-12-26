import PaleyCompression
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing

/-! Select independent rows over the fraction field, keeping the original
polynomial equations. No denominators enter the scalar count. -/
namespace Paley.Rows
open Matrix Module
variable {K R Y I G Z : Type*} [Field K] [CommRing R] [IsDomain R]
  [Fintype Y] [Fintype I] [Fintype G] [Fintype Z]

theorem choose_rows (A : Matrix Y I K) :
    ∃ f : Fin A.rank → Y, ∀ v : I → K, (∀ j, (A *ᵥ v) (f j) = 0) → A *ᵥ v = 0 := by
  classical
  obtain ⟨b,hb,hspan,hli⟩ := exists_linearIndependent K (Set.range A.row)
  let _ := ((Set.finite_range A.row).subset hb).fintype
  have hc : Fintype.card ↥b = A.rank := by
    rw [rank_eq_finrank_span_row,← hspan,← finrank_span_eq_card hli,Subtype.range_coe]
  let e := Fintype.equivFinOfCardEq hc
  choose f hf using (fun x : b => hb x.property)
  refine ⟨f ∘ e.symm,?_⟩
  intro v h
  have hall (x : I → K) (hx : x ∈ b) : x ⬝ᵥ v = 0 := by
    have h' := h (e ⟨x,hx⟩)
    rw [Function.comp_apply,e.symm_apply_apply,mulVec_apply,hf] at h'
    exact h'
  funext y
  rw [mulVec_apply]
  have hm : A.row y ∈ Submodule.span K b := by
    rw [hspan]
    exact Submodule.subset_span ⟨y,rfl⟩
  change A.row y ⬝ᵥ v = 0
  generalize A.row y = row at hm ⊢
  induction hm using Submodule.span_induction with
  | mem x h => exact hall x h
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,add_zero]
  | smul a x _ hx => rw [smul_dotProduct,hx,smul_zero]

omit [Fintype Y] in
theorem rank_bound (A : Matrix Y I K) (D : Matrix Y G K)
    (f : Z → I → K) (g : Z → G → K)
    (hi : LinearIndependent K f) (he : ∀ z, A *ᵥ f z = D *ᵥ g z) :
    A.rank + Fintype.card Z ≤ Fintype.card I + Fintype.card G := by
  let M : Matrix Y (I ⊕ G) K := Matrix.of fun y => Sum.elim (A y) (D y)
  let v := fun z => Sum.elim (f z) (-g z)
  have hv (z : Z) : v z ∈ LinearMap.ker M.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext y
    change (∑ i, M y i * v z i) = 0
    rw [Fintype.sum_sum_type]
    simp only [M,of_apply,v,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg]
    exact sub_eq_zero.mpr (congrFun (he z) y)
  let w : Z → LinearMap.ker M.mulVecLin := fun z => ⟨v z,hv z⟩
  have hw : LinearIndependent K w := by
    apply LinearIndependent.of_comp ((LinearMap.funLeft K K (Sum.inl : I → I ⊕ G)).comp
      (LinearMap.ker M.mulVecLin).subtype)
    exact hi
  have hdim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_sum] at hdim
  have ha : A.rank ≤ M.rank := M.rank_submatrix_le id Sum.inl
  exact (Nat.add_le_add ha hw.fintype_card_le_finrank).trans_eq hdim

omit [IsDomain R] [Fintype I] [Fintype Z] in
theorem independence_up (f : Z → I → R) (hi : LinearIndependent R f) :
    LinearIndependent (FractionRing R) (fun z => algebraMap R (FractionRing R) ∘ f z) := by
  apply (LinearIndependent.iff_fractionRing R (FractionRing R)).mp
  let L := (Algebra.linearMap R (FractionRing R)).compLeft I
  have h : Function.Injective L := by
    intro x y he
    exact funext fun i => IsFractionRing.injective R (FractionRing R) (congrFun he i)
  exact hi.map' L (LinearMap.ker_eq_bot.mpr h)

/-- For a polynomial system A with k independent inputs whose images
land in the span of g other columns, at most a+g-k rows suffice. -/
theorem select (A : Matrix Y I R) (D : Matrix Y G R)
    (f : Z → I → R) (g : Z → G → R)
    (hi : LinearIndependent R f) (he : ∀ z, A *ᵥ f z = D *ᵥ g z) :
    ∃ r, r ≤ Fintype.card I ∧ r + Fintype.card Z ≤ Fintype.card I + Fintype.card G ∧
    ∃ ρ : Fin r → Y, ∀ x : I → R, (∀ j, (A *ᵥ x) (ρ j) = 0) → A *ᵥ x = 0 := by
  let φ := algebraMap R (FractionRing R)
  let M := A.map φ
  have h (z) : M *ᵥ (φ ∘ f z) = D.map φ *ᵥ (φ ∘ g z) := by
    funext y
    unfold M
    rw [← φ.map_mulVec,← φ.map_mulVec,he]
  obtain ⟨ρ,hρ⟩ := choose_rows M
  refine ⟨M.rank,M.rank_le_card_width,
    rank_bound M (D.map φ) _ _ (independence_up f hi) h,ρ,?_⟩
  intro x hx
  have hy := hρ (φ ∘ x) (fun j => by unfold M; rw [← φ.map_mulVec,hx,map_zero])
  funext y
  apply IsFractionRing.injective R (FractionRing R)
  change φ ((A *ᵥ x) y) = φ 0
  rw [φ.map_mulVec,map_zero]
  exact congrFun hy y

section System
open Polynomial Finset
variable {p P d r : ℕ} [Fact p.Prime]

/-- Read a scalar array as polynomials in T of degree at most P. -/
noncomputable def unpack (p P : ℕ) [Fact p.Prime] (I : Type*) [Fintype I] :
    Scalars p (Fintype.card I) (P+1) →ₗ[ZMod p] (I → (ZMod p)[X]) :=
  LinearMap.pi fun i => (degreeLT (ZMod p) (P+1)).subtype.comp
    ((degreeLTEquiv (ZMod p) (P+1)).symm.toLinearMap.comp
      (LinearMap.funLeft _ _ (fun j => (Fintype.equivFin I i,j))))

theorem unpack_degree (x : Scalars p (Fintype.card I) (P+1)) (i : I) :
    (unpack p P I x i).natDegree ≤ P := by
  by_cases h : unpack p P I x i = 0
  · simp [h]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr
    (mem_degreeLT.mp ((degreeLTEquiv (ZMod p) (P+1)).symm
      (fun j => x (Fintype.equivFin I i,j))).property))

theorem unpack_injective : Function.Injective (unpack p P I) := by
  intro x y h
  funext z
  obtain ⟨i,j⟩ := z
  obtain ⟨k,rfl⟩ := (Fintype.equivFin I).surjective i
  have h' : (degreeLTEquiv (ZMod p) (P+1)).symm (fun j => x (Fintype.equivFin I k,j)) =
      (degreeLTEquiv (ZMod p) (P+1)).symm (fun j => y (Fintype.equivFin I k,j)) :=
    Subtype.ext (congrFun h k)
  exact congrFun ((degreeLTEquiv (ZMod p) (P+1)).symm.injective h') j

variable (A : Matrix Y I (ZMod p)[X])

omit [Fintype Y] in
theorem row_degree (ha : ∀ y i, (A y i).natDegree ≤ d)
    (x : Scalars p (Fintype.card I) (P+1)) (y : Y) :
    ((A *ᵥ unpack p P I x) y).natDegree ≤ d+P :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (ha y i) (unpack_degree x i))

noncomputable def system (P d : ℕ) (ρ : Fin r → Y) :
    Scalars p (Fintype.card I) (P+1) →ₗ[ZMod p] Scalars p r (P+1+d) :=
  LinearMap.pi fun z => (lcoeff _ z.2.val).comp
    ((∑ i, (LinearMap.mulLeft (ZMod p) (A (ρ z.1) i)).comp
      (LinearMap.proj i : (I → (ZMod p)[X]) →ₗ[ZMod p] (ZMod p)[X])).comp (unpack p P I))

omit [Fintype Y] in
theorem system_zero (ha : ∀ y i, (A y i).natDegree ≤ d) {ρ : Fin r → Y}
    (x : LinearMap.ker (system A P d ρ)) (k : Fin r) :
    (A *ᵥ unpack p P I x.val) (ρ k) = 0 := by
  ext i
  rw [coeff_zero]
  by_cases hi : i < P+1+d
  · have h := congrFun (LinearMap.mem_ker.mp x.property) (k,⟨i,hi⟩)
    simp only [system,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.sum_apply,
      LinearMap.mulLeft_apply,LinearMap.proj_apply,lcoeff_apply,Pi.zero_apply] at h
    exact h
  exact coeff_eq_zero_of_natDegree_lt ((row_degree A ha x.val _).trans_lt (by omega))

/-- Pass from the independent polynomial relations to the actual scalar
system in the definition of Encoding. Every nonzero kernel element gives
a nonzero degree-bounded coefficient vector annihilated by all rows. -/
theorem scalar_system (P d : ℕ) (ha : ∀ y i, (A y i).natDegree ≤ d)
    (D : Matrix Y G (ZMod p)[X]) (f : Z → I → (ZMod p)[X]) (g : Z → G → (ZMod p)[X])
    (hi : LinearIndependent (ZMod p)[X] f) (he : ∀ z, A *ᵥ f z = D *ᵥ g z) :
    ∃ ν, ν ≤ Fintype.card I ∧ Fintype.card Z ≤ ν + Fintype.card G ∧
    ∃ L : Scalars p (Fintype.card I) (P+1) →ₗ[ZMod p]
        Scalars p (Fintype.card I-ν) (P+1+d),
    ∀ x : LinearMap.ker L, x ≠ 0 →
      unpack p P I x.val ≠ 0 ∧ A *ᵥ unpack p P I x.val = 0 := by
  obtain ⟨r,hr,hz,ρ,hρ⟩ := select A D f g hi he
  refine ⟨Fintype.card I-r,by omega,by omega,?_⟩
  rw [Nat.sub_sub_self hr]
  refine ⟨system A P d ρ,fun x hx => ⟨?_,hρ _ (system_zero A ha x)⟩⟩
  intro h
  exact hx (Subtype.ext (unpack_injective (h.trans (map_zero _).symm)))
end System
end Paley.Rows

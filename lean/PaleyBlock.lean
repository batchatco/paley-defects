import PaleyProfile

/-! All three costs of (13) for one block of normalized relations. -/
namespace Paley.Growing
open Finset Polynomial Module
noncomputable section
variable {p b s q l P M N A L : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
  {I σ V : Type*} [Fintype σ] [DecidableEq σ] [AddCommGroup V] [Module (ZMod p) V]

def total (α : I → σ → ℕ) (i : I) := ∑ j, α i j

omit [DecidableEq σ] in
theorem total_le (α : I → σ → ℕ) (i : I) (j : σ) : α i j ≤ total α i :=
  single_le_sum (f := α i) (fun _ _ => Nat.zero_le _) (mem_univ j)

abbrev Forms (p P : ℕ) [Fact p.Prime] (V σ : Type*) [AddCommGroup V] [Module (ZMod p) V] :=
  ℕ → Fin (P+1) → V →ₗ[ZMod p] MvPolynomial σ (ZMod p)

structure Params (p n k b P M N A L : ℕ) : Prop where
  char : P+b < p
  order : A ≤ b
  width : L + k*b + 2*N ≤ M
  small : M ≤ p
  roots : (A+1)*(P+A) < (n-A)*(N-A)

def sliceDegree (d : σ) (b : ℕ) (f : MvPolynomial σ (ZMod p)) :=
  ∀ a j, (onPlane d a f).degreeOf j ≤ b

/-- For a nonzero relation the highest layer q lies within L of the block
endpoint l. The coefficient description includes all lower layers. -/
structure Block (C' : Coeff p V I) (α : I → σ → ℕ) (d : σ)
    (f : Forms p P V σ) (s l b N L : ℕ) : Prop where
  below : s+N < p
  leading : ∀ x : V, x ≠ 0 → ∃ q, q ≤ l ∧ l-q < L ∧ Fintype.card σ*b ≤ q ∧ q ≤ s ∧
    Profile C' α x s q b (fun m t => f m t x) ∧
    ∃ t, f q t x ≠ 0 ∧ sliceDegree d b (f q t x)

variable {C' : Coeff p V I} {α : I → σ → ℕ} {d : σ} {f : Forms p P V σ}

theorem block_slices (par : Params p B.card (Fintype.card σ) b P M N A L)
    (h : Block C' α d f s l b N L) :
    finrank (ZMod p) (LinearMap.ker (LinearMap.pi (remAt C' B M l))) ≤
      L*(P+1)*(b-A)^Fintype.card σ := by
  let Z := LinearMap.ker (LinearMap.pi (remAt C' B M l))
  have ha : A < p := by have := par.char; have := par.order; omega
  apply slice_cost (b := b) d (fun r : Fin L => labels p (↑(l-r.val)) A)
    (fun _ => labels_card _ ha) (fun r t => (f (l-r.val) t).comp Z.subtype)
  intro v hv
  have hx : v.val ≠ 0 := fun he => hv (Subtype.ext he)
  obtain ⟨q,hl,hL,hq,hs,profile,t,hne,hd⟩ := h.leading v.val hx
  refine ⟨⟨l-q,hL⟩,t,?_⟩
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,show l-(l-q) = q by omega]
  refine ⟨hne,profile.degree q t,?_⟩
  intro a ha'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha'
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  by_contra hn
  obtain ⟨β,hβ,hpoint⟩ := box_point _ (by have := par.char; omega : b < p) (hd _) hn
  have hroom : l-q+Fintype.card σ*b+2*N ≤ M := by have := par.width; omega
  have hz := profile.vanish hl hq hs h.below par.small hroom par.char par.order par.roots
    (fun i => congrFun (LinearMap.mem_ker.mp v.property) i) d hβ hj'
  rw [onPlane_eval d β (by have := rest_bound d hβ; have := par.order; omega)] at hpoint
  apply hpoint
  rw [← layer_coeff (fun t => f q t v.val) _ t,hz,coeff_zero]

variable [Fintype I]
def charge (B : Finset (ZMod p)) (α : I → σ → ℕ) (M : ℕ)
    (U : Submodule (ZMod p) (I → ZMod p)) (L P b A : ℕ) :=
  Fintype.card σ*M*finrank (ZMod p) U +
    B.card * weight (kernel B α M U) (total α) M +
    L*(P+1)*(b-A)^Fintype.card σ

theorem block_cost [FiniteDimensional (ZMod p) V]
    (par : Params p B.card (Fintype.card σ) b P M N A L)
    (h : Block C' α d f s l b N L)
    (U : Submodule (ZMod p) (I → ZMod p))
    (hn : ∀ x a t, (fun i => if total α i < M then (C' a i x).coeff t else 0) ∈ U)
    (grid : ∀ x, ∀ v : σ → ZMod p, (∀ j, v j ∈ B) → ∀ u ∈ B,
      ∑ i, foldAt C' l (node u) i x * denom v (M+l) (α i) = 0) :
    finrank (ZMod p) V ≤ charge B α M U L P b A := by
  have ht (x : V) (i : I) (a : ℕ) (ha : l < a+total α i) : C' a i x = 0 := by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨q,hl,_,_,_,pr,_⟩ := h.leading x hx
    exact pr.above a i (hl.trans_lt ha)
  have hd (x : V) (a : ℕ) (i : I) : (C' a i x).natDegree ≤ P := by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨q,_,_,_,_,pr,_⟩ := h.leading x hx
    by_cases ha : q < a + ∑ t, α i t
    · simp [pr.above a i ha]
    rw [pr.normalized a i (le_of_not_gt ha)]
    have hm : (multi p s (α i)).natDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply (natDegree_prod_le _ _).trans
      simp
    apply natDegree_mul_le.trans
    rw [hm,zero_add]
    apply natDegree_mul_le.trans
    rw [natDegree_natCast,zero_add]
    exact layer_degree _ _
  exact (grid_cost C' (total α) U ht hd hn α (total_le α) par.small grid).trans
    (Nat.add_le_add_left (block_slices par h) _)
end
end Paley.Growing

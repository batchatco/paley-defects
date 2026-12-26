import PaleyCRT
import PaleyDefects
import Mathlib.LinearAlgebra.Lagrange

/-! Free local data for Lemma 4. Use tensor products of Lagrange
polynomials on e nodes chosen separately in each row. If r ≥ e we
allocate no nodes to that row. This avoids division in a ring of jets. -/
namespace Paley
open Finset Polynomial Module
variable {K : Type*} [Field K] [DecidableEq K] {A B : Finset K} {e d J : ℕ}

structure Nodes (B E : Finset K) (e : ℕ) where
  live : Finset K
  good : live ⊆ B \ E
  size : live.card = e-E.card

variable {E : Finset K}

omit [Field K] in
theorem nodes_exist (hE : E ⊆ B) (he : e ≤ B.card) : Nonempty (Nodes B E e) := by
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq
    (show e-E.card ≤ (B \ E).card by rw [card_sdiff_of_subset hE]; omega)
  exact ⟨S,hS,hc⟩

noncomputable def Nodes.basis (s : Nodes B E e) (x : s.live) : K[X] :=
  Lagrange.basis (s.live ∪ E) id x.val

theorem Nodes.degree (s : Nodes B E e) (x : s.live) : (s.basis x).natDegree < e := by
  rw [basis, Lagrange.natDegree_basis (Set.injOn_id _)
    (mem_union_left _ x.property)]
  have hu := card_union_le s.live E
  have := s.size
  have := card_pos.mpr (show s.live.Nonempty from ⟨x,x.property⟩)
  omega

theorem Nodes.vanish (s : Nodes B E e) (x : s.live) {v : K} (hv : v ∈ E) :
    (s.basis x).eval v = 0 := by
  have hx := (mem_sdiff.mp (s.good x.property)).2
  exact Lagrange.eval_basis_of_ne (v := id) (show x.val ≠ v from fun he =>
    hx (he.symm ▸ hv)) (mem_union_right _ hv)

theorem Nodes.delta (s : Nodes B E e) (x y : s.live) :
    (s.basis x).eval y.val = if x = y then 1 else 0 := by
  split
  next h =>
    subst y
    exact Lagrange.eval_basis_self (Set.injOn_id _) (mem_union_left _ x.property)
  next h =>
    exact Lagrange.eval_basis_of_ne (v := id) (fun he => h (Subtype.ext he))
      (mem_union_left _ y.property)

noncomputable def Nodes.row (s : Nodes B E e) (v : Fin d → K) :
    ((Fin d → s.live) → K) →ₗ[K] K :=
  ∑ x : Fin d → s.live, (∏ i, (s.basis (x i)).eval (v i)) • LinearMap.proj x

theorem Nodes.recover (s : Nodes B E e) (x : Fin d → s.live)
    (c : (Fin d → s.live) → K) : s.row (fun i => (x i).val) c = c x := by
  simp only [row,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,delta]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp
  · intro y _ hy
    obtain ⟨i,h⟩ := Function.ne_iff.mp hy
    rw [prod_eq_zero (mem_univ i) (by simp [h]),zero_smul]

theorem Nodes.killed (s : Nodes B E e) {v : Fin d → K} {i : Fin d}
    (hi : v i ∈ E) (c : (Fin d → s.live) → K) : s.row v c = 0 := by
  simp only [row,LinearMap.sum_apply,LinearMap.smul_apply]
  exact sum_eq_zero fun x _ => by
    rw [prod_eq_zero (mem_univ i) (s.vanish _ hi),zero_smul]

variable {bad : K → Finset K}

/-- One free coefficient per row, jet index and surviving grid tuple. -/
abbrev Data (A : Finset K) (d J : ℕ) (s : ∀ a : A, Nodes B (bad a) e) :=
  (a : A) → Fin J → (Fin d → (s a).live) → K

theorem data_rank (s : ∀ a : A, Nodes B (bad a) e) :
    finrank K (Data A d J s) = sliceCount A (fun a => (bad a).card) d e J := by
  classical
  unfold Data sliceCount
  rw [finrank_pi_fintype,← sum_coe_sort A, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [finrank_pi_fintype]
  simp [(s a).size]

/-- Evaluation of Q(-T,v) in the sign convention of jetEquiv. -/
noncomputable def slicePoly (s : ∀ a : A, Nodes B (bad a) e) (v : Fin d → K) :
    Data A d J s →ₗ[K] K[X] :=
  (degreeLT K (A.card*J)).subtype.comp ((jetEquiv A J).symm.toLinearMap.comp
    (LinearMap.pi fun a => LinearMap.pi fun j =>
      ({ toFun := fun x => (s a).row v (x a j)
         map_add' := by intros; simp
         map_smul' := by intros; simp } : Data A d J s →ₗ[K] K)))

theorem slice_jets (s : ∀ a : A, Nodes B (bad a) e) (v : Fin d → K) (x : Data A d J s) :
    jetsAt A J (slicePoly s v x) = fun a j => (s a).row v (x a j) :=
  (jetEquiv A J).apply_symm_apply (fun a j => (s a).row v (x a j))

/-- The exceptional slice condition (6), with T reflected. -/
theorem slice_vanish (s : ∀ a : A, Nodes B (bad a) e) {v : Fin d → K}
    (x : Data A d J s) {a : A} {i : Fin d} (hi : v i ∈ bad a.val) :
    (X - C (-a.val))^J ∣ slicePoly s v x := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro j hj
  exact (congrFun (congrFun (slice_jets s v x) a) ⟨j,hj⟩).trans
    ((s a).killed hi _)

/-- Nonzero data force a nonzero evaluation on B^d. -/
theorem slice_nonzero (s : ∀ a : A, Nodes B (bad a) e) {x : Data A d J s} (hx : x ≠ 0) :
    ∃ v : Fin d → K, (∀ i, v i ∈ B) ∧ slicePoly s v x ≠ 0 := by
  by_contra! h
  apply hx
  funext a j y
  let v := fun i => (y i).val
  have hz := h v (fun i => (mem_sdiff.mp ((s a).good (y i).property)).1)
  have hy := congrFun (congrFun (slice_jets s v x) a) j
  rw [hz,map_zero] at hy
  exact ((s a).recover y (x a j)).symm.trans hy.symm

/-- A simultaneous linear test of cost (4) must miss a nonzero slice
whenever the proposed dimension inequality fails. -/
theorem slice_dimension {t : ℕ} (s : ∀ a : A, Nodes B (bad a) e)
    (test : Data A d J s →ₗ[K] (Fin (sliceCost t d e J) → K))
    (h : ∀ x, test x = 0 → ∀ v : Fin d → K, (∀ i, v i ∈ B) → slicePoly s v x = 0) :
    sliceCount A (fun a => (bad a).card) d e J ≤ sliceCost t d e J := by
  have hi : Function.Injective test := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    obtain ⟨v,hv,hne⟩ := slice_nonzero s hn
    exact hne (h x hx v hv)
  have := LinearMap.finrank_le_finrank_of_injective hi
  rwa [data_rank,finrank_pi,Fintype.card_fin] at this
end Paley

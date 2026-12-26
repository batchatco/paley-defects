import PaleyRecursion

/-! The base case for iteration. A nonzero rational-function kernel would
give a nonzero polynomial relation by taking a sufficiently high cap P. -/
namespace Paley.Growing
open Polynomial Finset Module Matrix
variable {p s R E k : ℕ} [Fact p.Prime] {σ J : Type*} [Fintype σ]
  [DecidableEq σ] [Fintype J]

theorem matrix_injective (B : Finset (ZMod p)) (τ : J → Tag σ R E)
    (hi : LinearIndependent (ZMod p) (atom p s ∘ τ)) (hr : R ≤ B.card)
    (x : J → (ZMod p)[X]) (hz : matrix B τ s *ᵥ x = 0) : x = 0 := by
  by_contra hne
  let w := fun j : J => (LinearMap.proj j : (J → (ZMod p)[X]) →ₗ[ZMod p] (ZMod p)[X])
  obtain ⟨q,hq,ht,hinit⟩ := highest τ w s (mix_ne τ w hi (x := x) hne)
  apply (hq.trans_le hr).not_ge
  apply grid_minimum coords_inj hinit ht
  intro u hu v hv
  have hR : x ∈ initialSpace (mix s τ w) coords (R+1) :=
    fun i a h => mix_high τ w x i a (Nat.le_of_succ_le h)
  apply rect_change hinit le_rfl hR
  exact (matrix_eval B τ w s x (⟨u,hu⟩,fun j => ⟨v j,hv j⟩)).symm.trans
    (congrFun hz _)

theorem matrix_nullity_zero (B : Finset (ZMod p)) (τ : J → Tag σ R E)
    (hi : LinearIndependent (ZMod p) (atom p s ∘ τ)) (hr : R ≤ B.card) :
    nullity (matrix B τ s) = 0 := by
  let H := (Fintype.card σ+1)*R
  let P := H*Fintype.card J
  obtain ⟨r,ρ,hl,hz⟩ := row_lower_bound (matrix B τ s) P H (matrix_degree B τ s)
  let L := Rows.system (matrix B τ s) P H ρ
  have he : LinearMap.ker L = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact Rows.unpack_injective (I := J) (P := P)
      ((matrix_injective B τ hi hr _ (hz ⟨x,hx⟩)).trans (map_zero _).symm)
  change (P+1)*_ ≤ P + finrank (ZMod p) (LinearMap.ker L) at hl
  rw [he,finrank_bot,add_zero] at hl
  by_contra! hn
  have h := Nat.mul_le_mul_left (P+1) (Nat.one_le_iff_ne_zero.mpr hn)
  omega

theorem base_case (B : Finset (ZMod p)) (hr : R ≤ B.card) :
    muDim B s E k R = 0 :=
  matrix_nullity_zero B _ (Classical.choose_spec (basis_tags p s R E (Fin (k-1)))).1 hr
end Paley.Growing

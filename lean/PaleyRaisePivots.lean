import PaleyRaiseSynthesis

/-! Restriction to all attainable leading exponents detects a polynomial
solution. A finite coefficient cap then recovers the exact rational nullity. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

open Module Matrix
variable {B : Finset (ZMod p)}

theorem detects {f : Arr p d} (hf : solution B s E R f) (hn : f ≠ 0) :
    ∃ a ∈ pivots B s E R d, f a ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a, f a ≠ 0 := Function.ne_iff.mp hn
  let S := (cube d R).filter fun i => f i ≠ 0
  have hi (i) (h : f i ≠ 0) : i ∈ S := mem_filter.mpr ⟨(space_short hf.1).inside _ h,h⟩
  obtain ⟨x,hx,hm⟩ := exists_max_image S toLex ⟨a,hi a ha⟩
  have h := (mem_filter.mp hx).2
  exact ⟨x,pivot_iff.mpr ⟨f,hf,h,fun i he => hm _ (hi i he)⟩,h⟩

theorem pivot_bound {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    {P : ℕ} (L : W →ₗ[ZMod p] Arr p d)
    (hd : ∀ x a, (L x a).natDegree ≤ P)
    (hz : ∀ x, solution B s E R (L x))
    (hi : ∀ x, x ≠ 0 → L x ≠ 0) :
    finrank (ZMod p) W ≤ (pivots B s E R d).card * (P+1) := by
  let S := pivots B s E R d
  let g : W →ₗ[ZMod p] (S × Fin (P+1) → ZMod p) :=
    LinearMap.pi fun z => (lcoeff _ z.2.val).comp ((LinearMap.proj z.1.val).comp L)
  have hg : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    obtain ⟨a,ha,hh⟩ := detects (hz x) (hi x hn)
    apply hh
    ext j
    rw [coeff_zero]
    by_cases hj : j < P+1
    · exact congrFun hx (⟨a,ha⟩,⟨j,hj⟩)
    exact coeff_eq_zero_of_natDegree_lt ((hd x a).trans_lt (by omega))
  have hh := LinearMap.finrank_le_finrank_of_injective hg
  simpa only [finrank_pi,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,S] using hh

theorem nullity_le_pivots (B : Finset (ZMod p)) {J : Type*} [Fintype J]
    (τ : J → Tag (Fin m) R E) (hi : LinearIndependent (ZMod p) (atom p s ∘ τ)) :
    nullity (matrix B τ s) ≤ (pivots B s E R (m+1)).card := by
  let D := matrix B τ s
  let H := (Fintype.card (Fin m)+1)*R
  let P := H*Fintype.card J
  obtain ⟨r,ρ,hl,hz⟩ := row_lower_bound D P H (matrix_degree B τ s)
  let W := LinearMap.ker (Rows.system D P H ρ)
  let L := (synth (p := p) τ s).comp ((Rows.unpack p P J).comp W.subtype)
  have hu (x : W) (hx : x ≠ 0) : L x ≠ 0 := by
    apply synth_ne τ hi
    intro he
    apply hx
    apply Subtype.ext
    exact Rows.unpack_injective (I := J) (P := P) (he.trans (map_zero _).symm)
  have hdim := pivot_bound L
    (fun x => synth_bound τ _ (fun j => Rows.unpack_degree (I := J) (P := P) x.val j))
    (fun x => synth_solution τ _ (hz x)) hu
  have h := hl.trans (Nat.add_le_add_left hdim P)
  by_contra! hn
  have h' := Nat.mul_le_mul_right (P+1) (Nat.succ_le_of_lt hn)
  rw [Nat.succ_mul, Nat.mul_comm (nullity _)] at h'
  change (P+1)*nullity (matrix B τ s) ≤ P + (pivots B s E R (m+1)).card*(P+1) at h
  omega

theorem pivot_card (B : Finset (ZMod p)) :
    (pivots B s E R (m+1)).card = muDim B s E (m+1) R :=
  le_antisymm (pivots_le B)
    (nullity_le_pivots B _ (Classical.choose_spec (basis_tags p s R E (Fin m))).1)

end
end Paley.Raise

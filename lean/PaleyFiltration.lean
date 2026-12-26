import PaleyBlock

/-! Exact block count and the scalar lower bound on the left of (13). -/
namespace Paley.Growing
open Module Finset Polynomial Matrix
noncomputable section

section Filtration
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Bound a filtered space by charging one complement per block. -/
theorem filtered_bound (T : ℕ → Submodule F V) (hT : Monotone T)
    (hz : T 0 = ⊥) {L c : ℕ}
    (step : ∀ a, ∀ Z : Submodule F (T (a+L)),
      (∀ x : Z, x ≠ 0 → x.val.val ∉ T a) → finrank F Z ≤ c) (j : ℕ) :
    finrank F (T (j*L)) ≤ j*c := by
  induction j with
  | zero => simp [hz]
  | succ j ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    let H := T (j*L+L)
    let U := (T (j*L)).comap H.subtype
    obtain ⟨Z,hz⟩ := U.exists_isCompl
    have hu : finrank F U = finrank F (T (j*L)) := by
      rw [← H.finrank_map_subtype_eq U]
      unfold U
      rw [Submodule.map_comap_subtype,inf_eq_right.mpr (hT (Nat.le_add_right _ _))]
    have he := step (j*L) Z (fun x hx hm =>
      hx (Subtype.ext ((Submodule.disjoint_def.mp hz.disjoint) x.val hm x.property)))
    rw [← Submodule.finrank_add_eq_of_isCompl hz,hu]
    exact Nat.add_le_add ih he
end Filtration

variable {p R L b P M N A s : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
  {I σ V : Type*} [Fintype σ] [DecidableEq σ] [AddCommGroup V] [Module (ZMod p) V]

def initialSpace (C' : Coeff p V I) (α : I → σ → ℕ) (r : ℕ) : Submodule (ZMod p) V where
  carrier := {x | ∀ i a, r ≤ a+total α i → C' a i x = 0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun hx hy i a h => by rw [map_add,hx i a h,hy i a h,add_zero]
  smul_mem' := fun c _ hx i a h => by rw [map_smul,hx i a h,smul_zero]

variable [Fintype I]

/-- Data read directly from a normalized family of polynomial grid relations.
The index σ enumerates the k−1 coordinates remaining after the first. -/
structure System (B : Finset (ZMod p)) (C' : Coeff p V I) (α : I → σ → ℕ) (d : σ)
    (f : Forms p P V σ) (U : Submodule (ZMod p) (I → ZMod p))
    (s R b M N : ℕ) : Prop where
  below : s+N < p
  leading : ∀ x : V, x ≠ 0 → ∃ q, q < R ∧ Fintype.card σ*b ≤ q ∧ q ≤ s ∧
    Profile C' α x s q b (fun m t => f m t x) ∧
    (∃ i a, a+total α i = q ∧ C' a i x ≠ 0) ∧
    ∃ t, f q t x ≠ 0 ∧ sliceDegree d b (f q t x)
  smaller : ∀ x a t, (fun i => if total α i < M then (C' a i x).coeff t else 0) ∈ U
  grid : ∀ l x, x ∈ initialSpace C' α (l+1) → ∀ v : σ → ZMod p, (∀ j, v j ∈ B) →
    ∀ u ∈ B, ∑ i, foldAt C' l (node u) i x * denom v (M+l) (α i) = 0

variable {C' : Coeff p V I} {α : I → σ → ℕ} {d : σ} {f : Forms p P V σ}
  {U : Submodule (ZMod p) (I → ZMod p)}

theorem System.bound [FiniteDimensional (ZMod p) V]
    (sys : System B C' α d f U s R b M N)
    (par : Params p B.card (Fintype.card σ) b P M N A L) (hL : 0 < L) :
    finrank (ZMod p) V ≤ ((R+L-1)/L)*charge B α M U L P b A := by
  let T := initialSpace C' α
  have mono : Monotone T := fun _ _ h _ hx i a ha => hx i a (h.trans ha)
  have hz : T 0 = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    by_contra hn
    obtain ⟨_,_,_,_,_,⟨i,a,_,hne⟩,_⟩ := sys.leading x hn
    exact hne (hx i a (Nat.zero_le _))
  have hceil : R ≤ (R+L-1)/L*L := by
    have h := Nat.lt_mul_div_succ (R+L-1) hL
    rw [mul_add,mul_one,mul_comm L] at h
    omega
  have hall : T ((R+L-1)/L*L) = ⊤ := by
    apply top_unique
    intro x _
    by_cases he : x = 0
    · rw [he]; exact Submodule.zero_mem _
    obtain ⟨q,hq,_,_,pr,_⟩ := sys.leading x he
    exact fun i a ha => pr.above a i ((hq.trans_le hceil).trans_le ha)
  have hs : finrank (ZMod p) V = finrank (ZMod p) (T ((R+L-1)/L*L)) := by
    rw [hall]; simp
  rw [hs]
  apply filtered_bound T mono hz
  intro r Z hz'
  let ι := (T (r+L)).subtype.comp Z.subtype
  let C₀ : Coeff p Z I := fun a i => (C' a i).comp ι
  let f₀ : Forms p P Z σ := fun a t => (f a t).comp ι
  have block : Block C₀ α d f₀ s (r+L-1) b N L := by
    refine ⟨sys.below,?_⟩
    intro x hx
    have hn : ι x ≠ 0 := fun he => hx (Subtype.ext (Subtype.ext he))
    obtain ⟨q,_,h1,h2,pr,⟨i,a,hi,hne⟩,t,ht,hdeg⟩ := sys.leading _ hn
    have hq : q < r+L := by
      by_contra! h
      exact hne (x.val.property i a (by omega))
    have hr : r ≤ q := by
      by_contra! h
      exact hz' x hx (fun i a ha => pr.above a i (h.trans_le ha))
    refine ⟨q,by omega,by omega,h1,h2,?_,t,ht,hdeg⟩
    exact ⟨pr.cover,pr.above,pr.normalized,pr.degree⟩
  apply block_cost par block U (fun x => sys.smaller (ι x))
  intro x v hv u hu
  have hmem : ι x ∈ initialSpace C' α (r+L-1+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r+L)]
    exact x.val.property
  simpa only [foldAt_apply,C₀,LinearMap.comp_apply] using
    sys.grid _ (ι x) hmem v hv u hu

section Rows
variable {Y J : Type*} [Fintype J] [Fintype Y]

def nullity (D : Matrix Y J (ZMod p)[X]) :=
  finrank (Rat p) (LinearMap.ker (D.map (embed p)).mulVecLin)

/-- The rank here is computed over the rational function field. The
polynomial unknowns and the linear equations are over the prime field. -/
theorem row_lower_bound (D : Matrix Y J (ZMod p)[X]) (P H : ℕ)
    (hd : ∀ y j, (D y j).natDegree ≤ H) :
    ∃ r : ℕ, ∃ ρ : Fin r → Y,
      (P+1)*nullity D ≤ H*Fintype.card J +
        finrank (ZMod p) (LinearMap.ker (Rows.system D P H ρ)) ∧
      ∀ x : LinearMap.ker (Rows.system D P H ρ),
        D *ᵥ Rows.unpack p P J x.val = 0 := by
  let D' := D.map (embed p)
  obtain ⟨ρ,hρ⟩ := Rows.choose_rows D'
  refine ⟨D'.rank,ρ,?_,?_⟩
  · let L := Rows.system D P H ρ
    have h := L.finrank_range_add_finrank_ker
    have he := L.range.finrank_le
    simp only [Scalars,finrank_pi,Fintype.card_prod,Fintype.card_fin] at h he
    have hh : D'.rank + nullity D = Fintype.card J := by
      rw [← finrank_pi (Rat p)]; exact D'.mulVecLin.finrank_range_add_finrank_ker
    have h1 := congrArg (fun t => t*(P+1)) hh
    have h2 := congrArg (fun t => t*H) hh
    change _ ≤ _ + finrank (ZMod p) (LinearMap.ker L)
    linarith only [h,he,h1,h2,Nat.zero_le (nullity D*H)]
  · intro x
    have he := hρ (embed p ∘ Rows.unpack p P J x.val)
      (fun j => by unfold D'; rw [← RingHom.map_mulVec,Rows.system_zero D hd x,map_zero])
    funext y
    apply IsFractionRing.injective (ZMod p)[X] (Rat p)
    change embed p _ = embed p _
    rw [RingHom.map_mulVec,Pi.zero_apply,map_zero]
    exact congrFun he y
end Rows
end
end Paley.Growing

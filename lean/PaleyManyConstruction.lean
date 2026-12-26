import PaleyManyGlobal

/-! Count both sets of leading coefficients and obtain the exact
GridAgreement used by the initial nullity estimate. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

abbrev Tests (t d e J : ℕ) :=
  (Fin (d*(t+J)) × Tail d e) ⊕ (Fin (d*J) × Idx d J e)

theorem tests_card (hj : 0 < J) : Fintype.card (Tests t d e J) = sliceCost t d e J := by
  simp only [Tests,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,count hj,
    Tail,Growing.Box,Fintype.card_fun,sliceCost]

variable {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
def tests (t D : ℕ) (q : Tail d e → W →ₗ[ZMod p] (ZMod p)[X])
    (w : Idx d J e → W →ₗ[ZMod p] (ZMod p)[X]) :
    W →ₗ[ZMod p] (Tests t d e J → ZMod p) :=
  LinearMap.pi fun l => match l with
    | .inl (i,j) => (lcoeff _ (D-d*(t+J)+i.val)).comp (q j)
    | .inr (i,u) => (lcoeff _ (D-d*J+i.val)).comp (w u)

theorem tested {q : Tail d e → W →ₗ[ZMod p] (ZMod p)[X]}
    {w : Idx d J e → W →ₗ[ZMod p] (ZMod p)[X]} {x : W} {D : ℕ}
    (hq : ∀ i, (q i x).degree < ↑D) (hw : ∀ u, (w u x).degree < ↑D)
    (hne : ∃ v, boxSum (fun i => q i x) v ≠ 0) (h : tests t D q w x = 0) :
    d*(t+J) < D ∧ (∀ i, (q i x).natDegree + d*(t+J) < D) ∧
      (∀ u, (w u x).natDegree + d*J < D) := by
  have hh (i) := Short.top_or_vanish (k := d*(t+J)) (hq i)
    (fun l => congrFun h (.inl (l,i)))
  obtain ⟨v,hv⟩ := hne
  have ht : d*(t+J) < D := by
    by_contra! hD
    apply hv
    exact sum_eq_zero fun i _ => by simp only [((hh i).resolve_left (by omega)).2,zero_mul]
  refine ⟨ht,fun i => (hh i).resolve_right (fun he => by omega),?_⟩
  have := Nat.mul_le_mul_left d (Nat.le_add_left J t)
  exact fun u => drop_top (by omega) (hw u) (fun l => congrFun h (.inr (l,u)))

variable {A B : Finset (ZMod p)} {H : Subgroup (ZMod p)ˣ} {c : ZMod p → (ZMod p)ˣ}

/-- Failure of (4) forces a cleared grid agreement with nonzero value.
The sizes e = |B| and J = p are allowed by this implication. -/
theorem agreement_of_excess (he : e ≤ B.card) (hj : 0 < J) (hp : J ≤ p)
    (h : sliceCost (Nat.card H) d e J < sliceCount A (rowCount B H c) d e J) :
    GridAgreement B (Nat.card H) e J d := by
  classical
  have hn (a : A) : Nonempty (Nodes B (exceptions B H c a.val) e) :=
    nodes_exist (filter_subset _ _) he
  let s := fun a => Classical.choice (hn a)
  let q := fun i : Tail d e => coord (J := J) s i
  let t := Nat.card H
  obtain ⟨w,hw,hl⟩ := lift A (show 0 < t from Nat.card_pos) hp q c
  let L := tests t (A.card*J) q w
  have hi : ¬ Function.Injective L := by
    intro hL
    have hd := LinearMap.finrank_le_finrank_of_injective hL
    rw [data_rank,Module.finrank_pi,tests_card hj] at hd
    exact h.not_ge hd
  have hh : ∃ x, L x = 0 ∧ x ≠ 0 := by
    by_contra! hn
    exact hi (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hn))
  obtain ⟨x,hx,hne⟩ := hh
  obtain ⟨v,hv,hv'⟩ := slice_nonzero s hne
  have hq : boxSum (fun i => q i x) v ≠ 0 := by
    intro hh
    apply hv'
    rw [← coord_value]
    exact (congrArg flipT hh).trans (map_zero _)
  obtain ⟨h0,hq',hw'⟩ := tested (coord_degree s x) (fun u => hw u x) ⟨v,hq⟩ hx
  exact many_global _ _ h0 hq' hw' (hl x)
    (fun _ _ _ hi => coord_vanish s x hi) ⟨v,hv,hq⟩

theorem slice_of_no_agreement (he : e ≤ B.card) (hj : 0 < J) (hp : J ≤ p)
    (hn : ¬ GridAgreement B (Nat.card H) e J d) :
    sliceCount A (rowCount B H c) d e J ≤ sliceCost (Nat.card H) d e J :=
  le_of_not_gt fun h => hn (agreement_of_excess he hj hp h)

end
end Paley.Raise

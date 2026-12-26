import PaleyLift

/-! Section 3 in dimension two. The test reads a fixed number of
coefficients, even when its entire input is forced to vanish. -/
namespace Paley
open Polynomial Finset
namespace Short

variable {K : Type*} [Field K] {J e t D k : ℕ}
theorem top_or_vanish {f : K[X]} (hd : f.degree < ↑D)
    (hh : ∀ i : Fin k, f.coeff (D-k+i.val) = 0) :
    f.natDegree + k < D ∨ (D ≤ k ∧ f = 0) := by
  by_cases hk : k < D
  · exact Or.inl (drop_top hk hd hh)
  right
  refine ⟨by omega,?_⟩
  ext i
  by_cases hi : i < D
  · simpa only [Nat.sub_eq_zero_of_le (le_of_not_gt hk),zero_add,coeff_zero] using
      hh ⟨i,by omega⟩
  · rw [coeff_zero]
    exact coeff_eq_zero_of_degree_lt (hd.trans_le (by exact_mod_cast (le_of_not_gt hi)))

abbrev Tests (t e J : ℕ) :=
  (Fin (2*(t+J)) × Fin e × Fin e) ⊕ (Fin (2*J) × Idx J e)

theorem tests_card (hJ : 0 < J) :
    Fintype.card (Tests t e J) = sliceCost t 2 e J := by
  simp only [Tests,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,count hJ,
    sliceCost,sq]

variable {V : Type*} [AddCommGroup V] [Module K V]

noncomputable def tests (t D : ℕ) (q : Fin e → Fin e → V →ₗ[K] K[X])
    (w : Idx J e → V →ₗ[K] K[X]) : V →ₗ[K] (Tests t e J → K) :=
  LinearMap.pi fun l => match l with
    | .inl (i,j,k) => (lcoeff K (D-2*(t+J)+i.val)).comp (q j k)
    | .inr (i,u) => (lcoeff K (D-2*J+i.val)).comp (w u)

theorem tested {q : Fin e → Fin e → V →ₗ[K] K[X]}
    {w : Idx J e → V →ₗ[K] K[X]} {x : V}
    (hq : ∀ i j, (q i j x).degree < ↑D) (hw : ∀ u, (w u x).degree < ↑D)
    (hne : ∃ i j, q i j x ≠ 0) (h : tests t D q w x = 0) :
    (∀ i j, (q i j x).natDegree + 2*(t+J) < D) ∧
      (∀ u, (w u x).natDegree + 2*J < D) := by
  have hh (i j) := top_or_vanish (k := 2*(t+J)) (hq i j)
    (fun l => congrFun h (.inl (l,i,j)))
  obtain ⟨i,j,hij⟩ := hne
  have ht := (hh i j).resolve_right (fun hx => hij hx.2)
  constructor
  · exact fun a b => (hh a b).resolve_right (fun he => by omega)
  · exact fun u => drop_top (by omega) (hw u) (fun l => congrFun h (.inr (l,u)))
end Short

variable {p J e : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
  {H : Subgroup (ZMod p)ˣ} {c : ZMod p → (ZMod p)ˣ}

/-- Unconditional Section 3 construction. No separation input is used. -/
theorem compression (he : 0 < e) (hj : 0 < J) (hp : J ≤ p) :
    Compression A B H c e J := by
  intro s
  let q := fun i k => coordinates (J := J) s i k
  let t := Nat.card H
  obtain ⟨w,hw,hl⟩ := Short.lift A (show 0 < t from Nat.card_pos) hp q c
  let L := Short.tests t (A.card*J) q w
  let E := Fintype.equivFinOfCardEq (Short.tests_card (e := e) (t := t) hj)
  refine ⟨(LinearMap.funLeft (ZMod p) (ZMod p) E.symm).comp L,?_⟩
  intro x hx hn
  have hz : L x = 0 := by
    funext z
    have hh := congrFun hx (E z)
    change L x (E.symm (E z)) = 0 at hh
    rwa [E.symm_apply_apply] at hh
  have hv : ∃ i j, q i j x ≠ 0 := by
    by_contra! h
    obtain ⟨v,_,hne⟩ := slice_nonzero s hn
    apply hne
    rw [← coordinates_value s x v]
    change (boxValue (fun i j => q i j x) v).comp (-X) = 0
    simp [boxValue,h]
  obtain ⟨hq,hw'⟩ := Short.tested (coordinates_degree s x) (fun u => hw u x) hv hz
  refine ⟨fun i j => q i j x, Short.pad (fun u => w u x), ⟨hq,?_,?_⟩,coordinates_value s x⟩
  · intro l i j
    unfold Short.pad
    split
    · exact hw' _
    · have := hq ⟨0,he⟩ ⟨0,he⟩
      rw [natDegree_zero]; omega
  · intro a ha v _
    exact hl x a ha v

theorem construction (w : Window p (Nat.card H) B.card e J) :
    Construction A B H c e J := by
  have hj := w.size.trans_le w.nj
  exact construction_of_compression w.pos hj
    (compression w.pos hj (by have := w.proper; have := w.jt; omega))

/-- Theorem 1 now depends solely on the encoding of an agreement. -/
theorem explicit_of_encoding (w : Window p (Nat.card H) B.card e J)
    (enc : Encoding B (Nat.card H) e J) :
    A.card*e*J ≤ 2*J*defect A B H c + 2*Nat.card H*e + 4*e*J + 4*J^2 :=
  explicit_reduction w (construction w) enc

theorem quantitative_of_encoding (hh : H ≠ ⊤)
    (hm : 500 ≤ A.card) (ht : A.card*B.card ≤ Nat.card H)
    (hs : 6000*Nat.card H ≤ A.card*B.card^2)
    (hc : 2000000*(Nat.card H)^2 ≤ A.card^3*B.card^2)
    (enc : ∀ e J, Window p (Nat.card H) B.card e J → Encoding B (Nat.card H) e J) :
    (A.card*B.card)^2 ≤ 30000*Nat.card H*defect A B H c :=
  quantitative_reduction hh hm ht hs hc (fun _ _ w => construction w) enc
end Paley

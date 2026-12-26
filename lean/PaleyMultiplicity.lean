import PaleyJets

/-! The last (Wronskian) step of the descent in Sections 5 and 7.
The outer variable in G is u. Its coefficients are polynomials in T. -/
namespace Paley
open Polynomial Matrix Finset Jets
variable {p : ℕ} [Fact p.Prime]

/-- A single fixed determinant absorbs the multiplicities from *different*
nonzero linear combinations at different points. -/
theorem wronskian_dvd {l N b : ℕ} (hl : l ≤ b + 1)
    (H : Fin l → (ZMod p)[X]) (c : Fin l → ZMod p) (x : ZMod p)
    (hne : ∑ i, c i • H i ≠ 0)
    (hd : (X - C x)^N ∣ ∑ i, c i • H i) :
    (X - C x)^(N-b) ∣ (block (jet 1 0 H) id).det := by
  let W := block (jet 1 0 H) id
  let f := ∑ i, c i • H i
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    simp [h] at hne
  have hu : IsUnit (C (c j) : (ZMod p)[X]) := (isUnit_iff_ne_zero.mpr hj).map C
  have he : (fun i : Fin l => (dOp 1)^[i.val] f) = W *ᵥ (fun i => C (c i)) := by
    funext i
    dsimp only [f]
    rw [dOp_sum]
    change _ = ∑ j, jet 1 0 H i.val j * C (c j)
    exact sum_congr rfl fun j _ => by rw [dOp_ordinary, smul_eq_C_mul, mul_comm]
  have hc := congrArg (fun v => (W.adjugate *ᵥ v) j) he
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul] at hc
  change (∑ i : Fin l, W.adjugate j i * (dOp 1)^[i.val] f) = W.det * C (c j) at hc
  change _ ∣ W.det
  apply hu.dvd_mul_right.mp
  rw [← hc]
  apply dvd_sum
  intro i _
  apply dvd_mul_of_dvd_right
  by_cases hm : N ≤ b
  · simp [Nat.sub_eq_zero_of_le hm]
  exact dvd_dOp_iter _ (dvd_trans (pow_dvd_pow _ (by omega)) hd)

theorem multiplicity_budget {K : Type*} [Field K] (B : Finset K)
    {m : ℕ} {f : K[X]} (hf : f ≠ 0)
    (hd : ∀ u ∈ B, (X - C (-u)) ^ m ∣ f) :
    B.card * m ≤ f.natDegree := by
  have hp : (∏ u ∈ B, (X - C (-u))^m) ∣ f := by
    apply prod_dvd_of_coprime _ hd
    intro i _ j _ hij
    exact (pairwise_coprime_X_sub_C (s := fun x : K => -x) neg_injective hij).pow
  have h := natDegree_le_of_dvd hp hf
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)] at h
  simpa [natDegree_pow] using h

/-- The Wronskian obstruction with a common coefficient family of size b+1. -/
theorem span_budget {N b D : ℕ} (hD : D < p)
    (S : Finset (ZMod p)) (F : Fin (b+1) → (ZMod p)[X])
    (hF : ∀ i, (F i).natDegree ≤ D)
    (hz : ∀ u ∈ S, ∃ f ∈ Submodule.span (ZMod p) (Set.range F),
      f ≠ 0 ∧ (X - C (-u))^N ∣ f) :
    S.card * (N-b) ≤ (b+1)*D := by
  classical
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent (ZMod p) (Set.range F)
  let _ := ((Set.finite_range F).subset hs).fintype
  let e := (Fintype.equivFin ↥s).symm
  let H := Subtype.val ∘ e
  have hcard : Fintype.card ↥s ≤ b+1 := by
    simpa using (Fintype.card_le_of_injective (Set.inclusion hs)
      (Set.inclusion_injective hs)).trans (Fintype.card_range_le F)
  have hH (i) : (H i).natDegree ≤ D := by
    obtain ⟨j,hj⟩ := hs (e i).property
    change (e i).val.natDegree ≤ D
    rw [← hj]; exact hF j
  have hw := wronskian_small_ne (one_ne_zero (α := (ZMod p)[X])) H
    (fun i => (hH i).trans_lt hD) (hli.comp e e.injective)
  refine (multiplicity_budget S hw ?_).trans
    ((degree_block_le _ _ ?_).trans (Nat.mul_le_mul_right D hcard))
  · intro u hu
    obtain ⟨f, hf, hn, hd⟩ := hz u hu
    have hr : Set.range H = s := by
      dsimp only [H]
      rw [Set.range_comp, e.surjective.range_eq]
      exact Set.image_univ.trans Subtype.range_coe
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p) (v := H)).mp
      (show f ∈ Submodule.span (ZMod p) (Set.range H) by rw [hr,hspan]; exact hf)
    exact wronskian_dvd hcard H c (-u) hn hd
  · intro i _ j
    simpa using degree_jet_le (s := 0) (g := (1 : (ZMod p)[X])) (A := 0)
      (by simp) (fun _ => by simp) hH i j

/-- Both descents end here. A nonzero polynomial G(T,u) of bidegree
at most (D,b), with D below the characteristic, cannot have too many
specializations divisible by high powers of T+u. -/
theorem bivariate_multiplicity {N b D : ℕ} (hD : D < p)
    (B : Finset (ZMod p)) (G : (ZMod p)[X][X]) (hne : G ≠ 0)
    (hb : G.natDegree ≤ b) (hG : ∀ i ≤ b, (G.coeff i).natDegree ≤ D)
    (hd : ∀ u ∈ B, (X - C (-u))^N ∣ G.eval (C u)) :
    (B.card - b) * (N-b) ≤ (b+1)*D := by
  classical
  let S := B.filter (fun u => G.eval (C u) = 0)
  have hs : S.card ≤ b := by
    by_contra! h
    apply hne
    exact G.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f := fun u : S => C u.val) (C_injective.comp Subtype.val_injective)
      (fun u => (mem_filter.mp u.property).2) (by simpa using hb.trans_lt h)
  let F : Fin (b+1) → (ZMod p)[X] := fun i => G.coeff i.val
  have hc := B.card_filter_add_card_filter_not (fun u => G.eval (C u) = 0)
  change S.card + _ = _ at hc
  refine (Nat.mul_le_mul_right (N-b) (show B.card-b ≤
    (B.filter fun u => ¬ G.eval (C u) = 0).card by omega)).trans
      (span_budget hD _ F (fun i => hG _ (Nat.le_of_lt_succ i.isLt)) ?_)
  intro u hu
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  refine ⟨_, ?_, hn, hd u hu⟩
  rw [eval_eq_sum_range' (show G.natDegree < b+1 by omega)]
  apply Submodule.sum_mem
  intro i hi
  rw [← map_pow, mul_comm, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, mem_range.mp hi⟩,rfl⟩)
end Paley

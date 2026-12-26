import PaleyRows

/-! The weighted dimension count in (13). The input coefficients live over
the ground field, whereas the smaller grid kernel lives over an extension. -/
namespace Paley.Growing
open Polynomial Finset Module
noncomputable section
variable {F K I : Type*} [Field F] [Field K]

/-- The part of W below cutoff j, including the boundary case j = 0. -/
def below (W : Submodule K (I → K)) (w : I → ℕ) (j : ℕ) :
    Submodule K (I → K) where
  carrier := {y | y ∈ W ∧ ∀ i, j ≤ w i → y i = 0}
  zero_mem' := ⟨W.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun hx hy => ⟨W.add_mem hx.1 hy.1,fun i hi => by
    rw [Pi.add_apply,hx.2 i hi,hy.2 i hi,add_zero]⟩
  smul_mem' := fun a _ hx => ⟨W.smul_mem a hx.1,fun i hi => by
    rw [Pi.smul_apply,hx.2 i hi,smul_zero]⟩

def weight (W : Submodule K (I → K)) (w : I → ℕ) (M : ℕ) :=
  ∑ j ∈ range M, finrank K (below W w (j+1))

def kill (W : Submodule K (I → K)) (i : I) :=
  W ⊓ LinearMap.ker (LinearMap.proj i : (I → K) →ₗ[K] K)

theorem weight_drop [Fintype I] {W : Submodule K (I → K)} {w : I → ℕ} {i : I}
    {y : I → K} (hy : y ∈ W) (hne : y i ≠ 0)
    (hmax : ∀ l, y l ≠ 0 → w l ≤ w i) (M : ℕ) :
    weight (kill W i) w M + (M - w i) ≤ weight W w M := by
  have hc : M - w i = ∑ j ∈ range M, if w i ≤ j then 1 else (0 : ℕ) := by
    rw [sum_boole, Nat.cast_id,show (range M).filter (fun j => w i ≤ j) = Ico (w i) M by
      ext j; simp [and_comm],Nat.card_Ico]
  unfold weight
  rw [hc,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hl : below (kill W i) w (j+1) ≤ below W w (j+1) :=
    fun _ hz => ⟨hz.1.1,hz.2⟩
  split
  · rename_i hj
    apply Submodule.finrank_lt_finrank_of_lt
    refine ⟨hl, fun h => hne ?_⟩
    have hj' : y ∈ below W w (j+1) := by
      refine ⟨hy,fun l hw => ?_⟩
      by_contra hn
      have := hmax l hn
      omega
    exact (h hj').1.2
  · rw [add_zero]
    exact Submodule.finrank_mono hl

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Count a single coordinate by dividing out its forced polynomial factor. -/
theorem coordinate_cost (L : V →ₗ[F] F[X]) {g : F[X]} (hg : g ≠ 0) {h M : ℕ}
    (hd : ∀ v, (L v).degree < ↑(g.natDegree*M))
    (hv : ∀ v, g^h ∣ L v) :
    finrank F (LinearMap.range L) ≤ g.natDegree*(M-h) := by
  let d := g.natDegree*(M-h)
  let f := (LinearMap.mulLeft F (g^h)).comp
    ((degreeLT F d).subtype.comp (degreeLTEquiv F d).symm.toLinearMap)
  have hsub : LinearMap.range L ≤ LinearMap.range f := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨q,hq⟩ := hv v
    have hq' : q ∈ degreeLT F d := by
      by_cases hz : q = 0
      · rw [hz]; exact Submodule.zero_mem _
      have hdeg := hd v
      rw [hq,← natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero _ hg) hz),
        natDegree_mul (pow_ne_zero _ hg) hz, natDegree_pow,mul_comm h] at hdeg
      rw [mem_degreeLT,← natDegree_lt_iff_degree_lt hz]
      unfold d
      rw [Nat.mul_sub]
      omega
    refine ⟨degreeLTEquiv F d ⟨q,hq'⟩,?_⟩
    simp [f,hq]
  simpa only [finrank_pi,Fintype.card_fin,d] using
    (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le f)

universe u
/-- Each pivot of weight h costs at most deg(g)·(M-h). Deleting its
coordinate drops the dimension at all cutoffs strictly above h. -/
theorem weighted_count [Fintype I] (φ : F[X] →+* K) (hinj : Function.Injective φ)
    (w : I → ℕ) (g : F[X]) (hg : g ≠ 0) (M : ℕ)
    (W : Submodule K (I → K)) :
    ∀ {D : Type u} [AddCommGroup D] [Module F D] [FiniteDimensional F D]
      (C : I → D →ₗ[F] F[X]),
      (∀ v, (∀ i, C i v = 0) → v = 0) →
      (∀ v, (fun i => φ (C i v)) ∈ W) →
      (∀ i v, (C i v).degree < ↑(g.natDegree*M)) →
      (∀ i v, g^(w i) ∣ C i v) →
      finrank F D ≤ g.natDegree * weight W w M := by
  classical
  generalize hw : finrank K W = d
  induction d using Nat.strong_induction_on generalizing W with
  | h d ih =>
    intro D _ _ _ C sep inside deg divides
    by_cases z : ∀ v : D, v = 0
    · let _ : Subsingleton D := ⟨fun x y => (z x).trans (z y).symm⟩
      rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le _
    push Not at z
    obtain ⟨v,hv⟩ := z
    let y := fun i => φ (C i v)
    have hs : (univ.filter fun i => y i ≠ 0).Nonempty := by
      by_contra! h
      exact hv (sep v fun i => hinj (by
        rw [map_zero]
        by_contra hn
        exact (notMem_empty i) (h ▸ mem_filter.mpr ⟨mem_univ i,hn⟩)))
    obtain ⟨i,hi,ht⟩ := exists_max_image _ w hs
    have hy : y ∈ W := inside v
    have hne := (mem_filter.mp hi).2
    have hlt : kill W i < W := ⟨inf_le_left,fun he => hne (he hy).2⟩
    have hd := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hw] at hd
    have hker := ih _ hd _ rfl (D := LinearMap.ker (C i))
      (fun j => (C j).comp (LinearMap.ker (C i)).subtype)
      (fun x hx => Subtype.ext (sep x.val hx))
      (fun x => ⟨inside x.val,show φ (C i x.val) = 0 by
        rw [LinearMap.mem_ker.mp x.property,map_zero]⟩)
      (fun j x => deg j x.val) (fun j x => divides j x.val)
    have hcost := coordinate_cost (C i) hg (h := w i) (M := M) (deg i) (divides i)
    have hdrop := weight_drop hy hne (w := w)
      (fun l hl => ht l (mem_filter.mpr ⟨mem_univ _,hl⟩)) M
    rw [← (C i).finrank_range_add_finrank_ker,add_comm]
    exact (Nat.add_le_add hker hcost).trans
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hdrop)
end
end Paley.Growing

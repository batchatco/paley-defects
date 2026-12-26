import PaleyDescent

/-! The one-variable remainder in Section 5. We clear M powers at a time.
When v=u, the factor U^(r+j) already supplies the j missing powers,
so M clearing powers suffice even on the diagonal. -/
namespace Paley
open Polynomial Finset
variable {K : Type*} [Field K] {B : Finset K} {M q : ℕ}

/-- Removing all terms with index ≥ M preserves the grid identity
modulo U^M after clearing. Includes the coincident-pole case U=V. -/
theorem cleared_truncation (U V : K[X]) (hUV : U = V ∨ IsCoprime U V)
    (hM : M ≤ q) (L W : ℕ → K[X]) (hw : ∀ j ≤ q, U^j ∣ W j)
    (hL : ∀ j < M, U^M ∣ L j - W j)
    (hgrid : ∑ j ∈ range (q+1), W j * V^(q-j) = 0) :
    U^M ∣ ∑ j ∈ range M, L j * V^(M-j) := by
  have hdiff : U^M ∣ (∑ j ∈ range M, L j * V^(M-j)) -
      ∑ j ∈ range M, W j * V^(M-j) := by
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro j hj
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (hL j (mem_range.mp hj)) _
  suffices h : U^M ∣ ∑ j ∈ range M, W j * V^(M-j) by
    simpa only [sub_add_cancel] using dvd_add hdiff h
  rcases hUV with he | hcop
  · subst V
    apply dvd_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hd := mul_dvd_mul (hw j (by omega)) (dvd_refl (U^(M-j)))
    rwa [← pow_add,Nat.add_sub_of_le hj'.le] at hd
  · apply (hcop.pow (n := q-M)).dvd_of_dvd_mul_right
    rw [sum_mul]
    have hs : (∑ j ∈ range M, W j * V^(M-j) * V^(q-M)) =
        ∑ j ∈ range M, W j * V^(q-j) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [mul_assoc,← pow_add,show M-j+(q-M) = q-j by omega]
    rw [hs]
    have hsd := sum_sdiff_eq_sub (range_mono (show M ≤ q+1 by omega))
      (f := fun j => W j * V^(q-j))
    rw [hgrid, zero_sub] at hsd
    rw [← dvd_neg, ← hsd]
    apply dvd_sum
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    rw [mem_range] at hj hj'
    exact dvd_mul_of_dvd_left ((pow_dvd_pow U (by omega : M ≤ j)).trans
      (hw j (by omega))) _

/-- Interpolate the polynomial with reversed coefficients, evaluated
at the translated labels T+v. -/
theorem reversed_zero (L : ℕ → K[X]) (hM : M < B.card)
    (h : ∀ v ∈ B, ∑ j ∈ range M, L j * (X - C (-v))^(M-j) = 0) :
    ∀ j < M, L j = 0 := by
  let f : K[X][X] := ∑ j ∈ range M, C (L j) * X^(M-j)
  have hdeg : f.natDegree ≤ M := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow]; omega)
  have hinj : Function.Injective (fun v : B => (X + C v.val : K[X])) := by
    intro v w he
    exact Subtype.ext (C_injective (add_left_cancel he))
  have hf : f = 0 := by
    apply f.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hinj
    · intro v
      simpa only [f,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,map_neg,sub_neg_eq_add]
        using h v v.property
    · simpa using hdeg.trans_lt hM
  intro j hj
  have hc := congrArg (fun g : K[X][X] => g.coeff (M-j)) hf
  dsimp only [f] at hc
  rw [finsetSum_coeff,coeff_zero,sum_eq_single_of_mem j (mem_range.mpr hj)] at hc
  · simpa only [coeff_C_mul_X_pow,ite_true] using hc
  · intro i hi hij
    have := mem_range.mp hi
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

/-- The imposed degree cap and the local congruences force every reduced
coefficient to be zero. The weaker cap deg L + M < nM suffices here. -/
theorem remainder_zero (hM : M < B.card) (L : ℕ → K[X])
    (hdeg : ∀ j < M, (L j).natDegree + M < B.card*M)
    (hgrid : ∀ u ∈ B, ∀ v ∈ B, (X - C (-u))^M ∣
      ∑ j ∈ range M, L j * (X - C (-v))^(M-j)) :
    ∀ j < M, L j = 0 := by
  apply reversed_zero L hM
  intro v hv
  by_cases h : M = 0
  · simp [h]
  by_contra hn
  have hu := multiplicity_budget B hn (fun u hu => hgrid u hu v hv)
  have hp := hdeg 0 (by omega)
  have he : (∑ j ∈ range M, L j * (X - C (-v))^(M-j)).natDegree ≤ B.card*M-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have := hdeg j (mem_range.mp hj)
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    omega
  omega

variable {p b s P r N : ℕ} [Fact p.Prime]
/-- W is the coefficient sequence of the original grid relation, after
clearing the first variable. The identity uses all q+1 terms. -/
noncomputable def clearedRow (s q r : ℕ) (F : ℕ → (ZMod p)[X][X]) (u : ZMod p)
    (j : ℕ) : (ZMod p)[X] :=
  let U := X - C (-u)
  U^(r+j) * (↑(s.choose j) * indexSum s q j U F)

/-- A relation with leading total degree q. F a is its layer q-a in
the index variable j. No assumption about remainder vanishing is made. -/
structure Relation (B : Finset (ZMod p)) (s q b P N : ℕ)
    (F : ℕ → (ZMod p)[X][X]) : Prop where
  top : F 0 ≠ 0
  large : B.card ≤ q
  binomial : q ≤ s
  below : s+N < p
  indexDegree : ∀ a < N, (F a).natDegree ≤ b
  coeffDegree : ∀ a ≤ b, ∀ j ≤ q, ((F a).eval (j : (ZMod p)[X])).natDegree ≤ P
  grid : ∀ u ∈ B, ∀ v ∈ B,
    ∑ j ∈ range (q+1), clearedRow s q 0 F u j * (X - C (-v))^(q-j) = 0

variable {S : Finset (ZMod p)} {F : ℕ → (ZMod p)[X][X]}

theorem Relation.shifted (h : Relation S s q b P N F) (r : ℕ)
    (u : ZMod p) (hu : u ∈ S) (v : ZMod p) (hv : v ∈ S) :
    ∑ j ∈ range (q+1), clearedRow s q r F u j * (X - C (-v))^(q-j) = 0 := by
  have he := congrArg (fun f => (X - C (-u))^r * f) (h.grid u hu v hv)
  simpa only [mul_sum,clearedRow,pow_add,zero_add,mul_zero,mul_assoc] using he

/-- With the high M² coefficients zero, the remainder vanishes identically
and produces exactly the short interval of divisibilities used in Section 5. -/
theorem Relation.toLayer (h : Relation S s q b P N F) (hM : M < S.card)
    (hr : r + (N+b) + N ≤ M) (hn : 0 < N)
    (L : ℕ → (ZMod p)[X]) (hdeg : ∀ j < M, (L j).natDegree + M < S.card*M)
    (hl : ∀ u ∈ S, ∀ j < M, (X-C (-u))^M ∣ L j - clearedRow s q r F u j) :
    Layer S s q b P N M r F := by
  have hz : ∀ j < M, L j = 0 := by
    apply remainder_zero hM L hdeg
    intro u hu v hv
    have hcop : X-C (-u) = X-C (-v) ∨ IsCoprime (X-C (-u)) (X-C (-v)) := by
      by_cases he : u = v
      · exact Or.inl (by rw [he])
      exact Or.inr (pairwise_coprime_X_sub_C (s := fun x : ZMod p => -x) neg_injective he)
    refine cleared_truncation _ _ hcop (hM.le.trans h.large) L
      (clearedRow s q r F u) ?_ (hl u hu) (h.shifted r u hu v hv)
    intro j _
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_add_left j r)) _
  refine ⟨h.top,by have := h.large; omega,h.binomial,h.below,h.indexDegree,h.coeffDegree,hr,?_⟩
  intro u hu j hj
  have hj' : j < M := by omega
  have hd := hl u hu j hj'
  rw [hz j hj',zero_sub,dvd_neg] at hd
  exact hd
end Paley

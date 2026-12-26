import PaleyCutoffs
import PaleyIndex

/-! The terminal part of the two-variable descent, from the coefficient
form of (10) through interpolation and the Wronskian contradiction. -/
namespace Paley
open Polynomial Finset
variable {p s q j b P N M : ℕ} [Fact p.Prime]

noncomputable def witnessPoly (s q j : ℕ) (F : ℕ → (ZMod p)[X][X]) :
    (ZMod p)[X][X] :=
  ∑ a ∈ range (q-j+1), (X + C X)^a *
    C (↑(s.choose (q-j-a)) * (F a).eval (j : (ZMod p)[X]))

theorem witness_eval (F : ℕ → (ZMod p)[X][X]) (u : ZMod p) :
    (witnessPoly s q j F).eval (C u) = indexSum s q j (X - C (-u)) F := by
  simp only [witnessPoly,indexSum,eval_finsetSum,eval_mul,eval_pow,eval_add,eval_X,eval_C,
    map_neg,sub_neg_eq_add,add_comm (C u) X,mul_assoc]

theorem witness_ne (hs : q ≤ s) (hp : s < p) (F : ℕ → (ZMod p)[X][X])
    (hf : (F 0).eval (j : (ZMod p)[X]) ≠ 0) : witnessPoly s q j F ≠ 0 := by
  have ha : (witnessPoly s q j F).eval (-X) ≠ 0 := by
    rw [witnessPoly,eval_finsetSum,sum_eq_single_of_mem 0 (by simp)]
    · simp only [pow_zero,one_mul,eval_C,Nat.sub_zero]
      exact mul_ne_zero (unit_choose hp (show q-j ≤ s by omega)).ne_zero hf
    · intro a _ ha
      simp [ha]
  intro h
  exact ha (by rw [h,eval_zero])

theorem witness_bounds (F : ℕ → (ZMod p)[X][X]) (hj : q-j ≤ b)
    (hT : ∀ a ≤ b, ((F a).eval (j : (ZMod p)[X])).natDegree ≤ P) :
    (witnessPoly s q j F).natDegree ≤ b ∧
    ∀ i ≤ b, ((witnessPoly s q j F).coeff i).natDegree ≤ P+b := by
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro a ha
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero,natDegree_pow_X_add_C]
    exact (Nat.le_of_lt_succ (mem_range.mp ha)).trans hj
  · intro i _
    rw [witnessPoly,finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro a ha
    have hab := (Nat.le_of_lt_succ (mem_range.mp ha)).trans hj
    rw [coeff_mul_C,coeff_X_add_C_pow]
    apply natDegree_mul_le.trans
    refine (Nat.add_le_add natDegree_mul_le natDegree_mul_le).trans ?_
    rw [natDegree_X_pow,natDegree_natCast,natDegree_natCast]
    have := hT a hab
    omega

/-- Coefficients of the cleared expression in (10). F a is the layer
of total degree q-a after substituting the first index q-a-j. The first
layer is nonzero. The shifted exponent r is q₀-q. -/
structure Layer (B : Finset (ZMod p)) (s q b P N M r : ℕ)
    (F : ℕ → (ZMod p)[X][X]) : Prop where
  top : F 0 ≠ 0
  total : b ≤ q
  binomial : q ≤ s
  below : s+N < p
  indexDegree : ∀ a < N, (F a).natDegree ≤ b
  coeffDegree : ∀ a ≤ b, ∀ j ≤ q, ((F a).eval (j : (ZMod p)[X])).natDegree ≤ P
  room : r + (N+b) + N ≤ M
  cleared : ∀ u ∈ B, ∀ j ≤ min q (N+b),
    let U := X - C (-u)
    U^M ∣ U^(r+j) * (↑(s.choose j) * indexSum s q j U F)

variable {B : Finset (ZMod p)} {r : ℕ} {F : ℕ → (ZMod p)[X][X]}

theorem Layer.propagated (h : Layer B s q b P N M r F) (u : ZMod p) (hu : u ∈ B) :
    ∀ j ≤ q, (X - C (-u))^N ∣ indexSum s q j (X - C (-u)) F := by
  apply propagate_index h.binomial h.below _ _ h.indexDegree
  intro j hj
  have hu' := unit_choose (show s < p by have := h.below; omega)
    ((le_min_iff.mp hj).1.trans h.binomial)
  apply hu'.dvd_mul_left.mp
  have ht : r+j+N ≤ M := by have := h.room; omega
  have hd := dvd_trans (pow_dvd_pow (X - C (-u)) ht) (h.cleared u hu j hj)
  rw [pow_add] at hd
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero (-u)))).mp hd

/-- This is the final contradiction used in the proof of (9), for k = 2. -/
theorem Layer.bound (h : Layer B s q b P N M r F) (hN : 0 < N)
    (hp : P+b < p) : (B.card-b)*(N-b) ≤ (b+1)*(P+b) := by
  obtain ⟨j,hj,hb,hn⟩ : ∃ j ≤ q, q-j ≤ b ∧ (F 0).eval (j : (ZMod p)[X]) ≠ 0 := by
    by_contra! hf
    apply h.top
    let f : Fin (b+1) → (ZMod p)[X] := fun i => ↑(q-i.val)
    have hi : Function.Injective f := by
      intro i j he
      have hq := h.total
      have hqp := h.binomial.trans_lt ((Nat.le_add_right s N).trans_lt h.below)
      have he' := congrArg (eval 0) he
      dsimp only [f] at he'
      rw [eval_natCast,eval_natCast,ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he'
      exact Fin.ext (by omega)
    apply (F 0).eq_zero_of_natDegree_lt_card_of_eval_eq_zero hi
    · exact fun i => hf _ (Nat.sub_le _ _) (by omega)
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (h.indexDegree 0 hN)
  have hg := witness_ne h.binomial ((Nat.le_add_right s N).trans_lt h.below) F hn
  obtain ⟨hd,hc⟩ := witness_bounds (s := s) F hb (fun a ha => h.coeffDegree a ha j hj)
  apply bivariate_multiplicity hp B _ hg hd hc
  intro u hu
  rw [witness_eval]
  exact h.propagated u hu j hj

theorem exclude_layer {t e J R : ℕ}
    (w : Window p t B.card e J) (c : Cutoffs p B.card e J b R P N M)
    {a ν : ℕ} (ha : a ≤ 4*e*R) (hv : J*e ≤ ν + 4*e^2)
    (outcome : (P+1)*ν ≤ 2*R*a + (R/N+1)*(2*M^2) ∨
      ∃ s q r F, Layer B s q b P N M r F) : False := by
  rcases outcome with h | ⟨_,_,_,_,h⟩
  · exact descent_contradiction w c ha hv h
  · exact c.roots.not_ge (h.bound (Nat.zero_le b |>.trans_lt c.long) c.char)
end Paley

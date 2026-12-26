import PaleyWide

/-! Interpolation at low degree and the explicit finite-dimensional
obstruction to a large kernel of the normalized grid map. -/
namespace Paley
open Polynomial Finset Module
variable {K : Type*} [Field K] {B : Finset K} {q : ℕ}

theorem reversed_interpolation (L : ℕ → K[X]) (hq : q < B.card)
    (hz : ∀ u ∈ B, ∑ i ∈ range (q+1), L i * (X-C (-u))^(q-i) = 0) :
    ∀ i ≤ q, L i = 0 := by
  let g : K[X][X] := ∑ i ∈ range (q+1), C (L i) * X^(q-i)
  have hd : g.natDegree ≤ q := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow]; omega)
  have hinj : Function.Injective (fun u : B => (X+C u.val : K[X])) := by
    intro u v h
    exact Subtype.ext (C_injective (add_left_cancel h))
  have hg : g = 0 := by
    apply g.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hinj
    · intro u
      simpa only [g,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,map_neg,sub_neg_eq_add]
        using hz u u.property
    · simpa using hd.trans_lt hq
  intro i hi
  have hc := congrArg (fun f : K[X][X] => f.coeff (q-i)) hg
  dsimp only [g] at hc
  rw [finsetSum_coeff,coeff_zero,sum_eq_single_of_mem i (mem_range.mpr (by omega))] at hc
  · simpa only [coeff_C_mul_X_pow,ite_true] using hc
  · intro j hj hne
    have := mem_range.mp hj
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

/-- A nonzero polynomial vanishing on the reciprocal grid has total degree
at least |B|. The coefficient array has triangular support. -/
theorem grid_order (D : ℕ → ℕ → K[X]) (hne : ∃ i j, i+j = q ∧ D i j ≠ 0)
    (hz : ∀ u ∈ B, ∀ v ∈ B,
      ∑ j ∈ range (q+1), (∑ i ∈ range (q-j+1), D i j * (X-C (-u))^(q-i)) *
        (X-C (-v))^(q-j) = 0) : B.card ≤ q := by
  by_contra! hq
  obtain ⟨i,j,hij,hij'⟩ := hne
  apply hij'
  refine reversed_interpolation (fun k => D k j) (show q-j < B.card by omega) ?_ i (by omega)
  intro u hu
  have h := reversed_interpolation _ hq (hz u hu) j (by omega)
  apply mul_left_cancel₀ (pow_ne_zero j (X_sub_C_ne_zero (-u)))
  rw [mul_zero,mul_sum]
  refine Eq.trans (sum_congr rfl ?_) h
  intro k hk
  have := mem_range.mp hk
  rw [mul_left_comm,← pow_add,show j+(q-j-k) = q-k by omega]

section Normalized
variable {p s R b P N a ν t e J : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- Direct coefficient description after eliminating the first index on
each diagonal, before forming the polynomials used for interpolation.
The relation is evaluated on B² with both denominators cleared. -/
structure GridVector (A : Coeffs p V) (x : V) (S : Finset (ZMod p))
    (s q b P : ℕ) (g : ℕ → (ZMod p)[X][X]) : Prop where
  top : ∃ i j, i+j = q ∧ A i j x ≠ 0
  above : ∀ i j, q < i+j → A i j x = 0
  diagonal : ∀ i j, i+j ≤ q → A i j x =
    ↑(s.choose j) * (↑(s.choose i) * (g (i+j)).eval (j : (ZMod p)[X]))
  deg : ∀ l, (g l).natDegree ≤ b
  coeff : ∀ l k, ((g l).coeff k).natDegree ≤ P
  grid : ∀ u ∈ S, ∀ v ∈ S,
    ∑ j ∈ range (q+1), (∑ i ∈ range (q-j+1), A i j x * (X-C (-u))^(q-i)) *
      (X-C (-v))^(q-j) = 0

theorem GridVector.presented {A : Coeffs p V} {x : V} {g : ℕ → (ZMod p)[X][X]}
    (h : GridVector A x S s q b P g) (hs : q ≤ s) (hp : s+N < p) :
    Presented A x S s q b P N (fun d => g (q-d)) := by
  have layers : ∀ j ≤ q, ∀ d ≤ q-j, A (q-j-d) j x =
      ↑(s.choose j) * (↑(s.choose (q-j-d)) * (g (q-d)).eval (j : (ZMod p)[X])) := by
    intro j hj d hd
    rw [h.diagonal _ _ (by omega),show q-j-d+j = q-d by omega]
  refine ⟨⟨?_,grid_order (fun i j => A i j x) h.top h.grid,hs,hp,
    fun _ _ => h.deg _,?_,?_⟩,h.above,layers⟩
  · obtain ⟨i,j,hij,hne⟩ := h.top
    intro hz
    rw [h.diagonal i j hij.le,hij,show g q = 0 by simpa using hz] at hne
    simp at hne
  · intro d _ j _
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (h.deg (q-d)))]
    apply natDegree_sum_le_of_forall_le
    intro k _
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_natCast,mul_zero,add_zero]
    exact h.coeff _ _
  · intro u hu v hv
    refine Eq.trans (sum_congr rfl ?_) (h.grid u hu v hv)
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    apply congrArg (· * (X-C (-v))^(q-j))
    conv_rhs => rw [← sum_range_reflect]
    simp only [clearedRow,indexSum,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hd' := Nat.le_of_lt_succ (mem_range.mp hd)
    rw [Nat.add_sub_cancel,layers j hj' d hd',show q-(q-j-d) = j+d by omega,
      zero_add,pow_add]
    ring

/-- The domain contains a polynomial coefficient of degree ≤ P per
basis vector. Each independent grid row costs P+1+2R scalars. -/
abbrev Scalars (p a h : ℕ) := Fin a × Fin h → ZMod p

theorem kernel_budget (hν : ν ≤ a)
    (L : Scalars p a (P+1) →ₗ[ZMod p] Scalars p (a-ν) (P+1+2*R)) :
    (P+1)*ν ≤ 2*R*a + finrank (ZMod p) (LinearMap.ker L) := by
  have h := L.finrank_range_add_finrank_ker
  have h' := L.range.finrank_le
  simp only [Scalars,finrank_pi,Fintype.card_prod,Fintype.card_fin] at h h'
  have ht := congrArg (fun z : ℕ => z*(P+1+2*R)) (Nat.sub_add_cancel hν)
  linarith only [h,h',ht,Nat.zero_le (ν*R)]

/-- The entire two-variable descent for a system of independent cleared
evaluation rows with a normalized coefficient representation of its kernel. -/
theorem normalized_descent (w : Wide p t S.card e J)
    (hR : R = 2*J+4*e) (hP : P = 159*J/4)
    (ha : a ≤ 4*e*R) (hν : ν ≤ a)
    (L : Scalars p a (P+1) →ₗ[ZMod p] Scalars p (a-ν) (P+1+2*R))
    (A : Coeffs p (LinearMap.ker L))
    (hgrid : ∀ x, x ≠ 0 → ∃ q g, q < R ∧
      GridVector A x S (p-t+2*e-1) q (4*e-2) P g) :
    ν + 4*e^2 < J*e := by
  by_contra! hv
  subst R P
  apply wide_exclusion A w w.cutoffs ha hv (kernel_budget hν L)
  intro x hx
  obtain ⟨q,g,hq,h⟩ := hgrid x hx
  have ht := w.proper
  have hj := w.jt
  have hn := w.nj
  have he := w.small
  have hN := w.cutoffs.short
  exact ⟨_,q,_,hq,h.presented (by omega) (by omega)⟩
end Normalized
end Paley

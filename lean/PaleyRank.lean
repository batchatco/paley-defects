import PaleyCRT
import PaleyRemainder

/-! A simultaneous block injection in place of the dimension pigeonhole.
Take M high coefficients in each of M rows for every block. A relation
in the joint kernel would contradict the Wronskian bound in its top block. -/
namespace Paley
open Polynomial Finset Module
variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable {R s q b P N M t e J : ℕ} {B : Finset (ZMod p)}

/-- A i j gives the coefficient of x^i y^j as a linear function on V. -/
abbrev Coeffs (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :=
  ℕ → ℕ → V →ₗ[ZMod p] (ZMod p)[X]

/-- A normalized grid relation presented by its top degree and the
restricted layer polynomials. -/
structure Presented (A : Coeffs p V) (x : V) (B : Finset (ZMod p))
    (s q b P N : ℕ) (F : ℕ → (ZMod p)[X][X]) : Prop extends Relation B s q b P N F where
  above : ∀ i j, q < i+j → A i j x = 0
  layers : ∀ j ≤ q, ∀ a ≤ q-j, A (q-j-a) j x =
    ↑(s.choose j) * (↑(s.choose (q-j-a)) * (F a).eval (j : (ZMod p)[X]))

noncomputable def truncate (A : Coeffs p V) (l j : ℕ) (u : ZMod p) :
    V →ₗ[ZMod p] (ZMod p)[X] :=
  ∑ i ∈ range (l-j+1), (LinearMap.mulLeft (ZMod p) ((X-C (-u))^(l-i))).comp (A i j)

variable {A : Coeffs p V} {x : V} {F : ℕ → (ZMod p)[X][X]}

theorem Presented.truncate_eq (h : Presented A x B s q b P N F)
    {l j : ℕ} (hl : q ≤ l) (hj : j ≤ q) (u : ZMod p) :
    truncate A l j u x = clearedRow s q (l-q) F u j := by
  simp only [truncate,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply]
  rw [← sum_subset (range_mono (by omega : q-j+1 ≤ l-j+1)) (by
    intro i _ hi
    rw [mem_range] at hi
    rw [h.above _ _ (by omega),mul_zero])]
  rw [← sum_range_reflect]
  simp only [clearedRow, indexSum, mul_sum]
  apply sum_congr rfl
  intro a ha
  have ha' := Nat.le_of_lt_succ (mem_range.mp ha)
  rw [Nat.add_sub_cancel,h.layers j hj a ha',
    show l-(q-j-a) = l-q+j+a by omega,pow_add _ (l-q+j)]
  ring

noncomputable def liftRow (A : Coeffs p V) (B : Finset (ZMod p))
    (M l j : ℕ) : V →ₗ[ZMod p] (ZMod p)[X] :=
  (interpolate B M).comp (LinearMap.pi fun u => truncate A l j u.val)

noncomputable def probes (A : Coeffs p V) (B : Finset (ZMod p))
    (R M N : ℕ) : V →ₗ[ZMod p] ((Fin (R/N+1) × Fin M × Fin M) → ZMod p) :=
  LinearMap.pi fun z => (lcoeff _ (B.card*M-M+z.2.2.val)).comp
    (liftRow A B M (z.1.val*N+(N-1)) z.2.1.val)

theorem Presented.detected (h : Presented A x B s q b P N F)
    (hR : q < R) (hn : b < N) (hm : 3*N+b ≤ M) (hM : M < B.card)
    (hp : P+b < p) (hroot : (b+1)*(P+b) < (B.card-b)*(N-b)) :
    probes A B R M N x ≠ 0 := by
  intro hz
  have hn' : 0 < N := by omega
  have hpos : 0 < M := by omega
  have ht : M < B.card*M := by
    have := Nat.mul_lt_mul_of_pos_right (show 1 < B.card by omega) hpos
    simpa using this
  let l := q/N*N+(N-1)
  have hl : q ≤ l := by
    have := Nat.lt_div_mul_add (a := q) hn'
    unfold l; omega
  have hr : l-q+(N+b)+N ≤ M := by
    have := Nat.div_mul_le_self q N
    unfold l; omega
  let L := fun j => liftRow A B M l j x
  have hd : ∀ j < M, (L j).natDegree + M < B.card*M := by
    intro j hj
    apply drop_top ht (interpolate_degree B M (fun u => truncate A l j u.val x))
    intro i
    exact congrFun hz (⟨q/N, Nat.lt_succ_of_le (Nat.div_le_div_right hR.le)⟩,⟨j,hj⟩,i)
  apply hroot.not_ge
  refine Layer.bound (s := s) (q := q) (r := l-q) (F := F) (M := M) ?_ hn' hp
  refine h.toRelation.toLayer hM hr hn' L hd ?_
  intro u hu j hj
  rw [← h.truncate_eq hl (by have := h.large; omega) u]
  exact interpolate_spec B M (fun v => truncate A l j v.val x) ⟨u,hu⟩

/-- Finite-dimensional form of the two-variable descent. Here V is the
space of grid relations with polynomial coefficients of degree at most P.
This estimate pays M² per block, half the cost used in (9). -/
theorem relation_rank (A : Coeffs p V)
    (hn : b < N) (hm : 3*N+b ≤ M) (hM : M < B.card)
    (hp : P+b < p) (hroot : (b+1)*(P+b) < (B.card-b)*(N-b))
    (present : ∀ x : V, x ≠ 0 → ∃ s q F, q < R ∧ Presented A x B s q b P N F) :
    finrank (ZMod p) V ≤ (R/N+1)*M^2 := by
  have hi : Function.Injective (probes A B R M N) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hne
    obtain ⟨s,q,F,hR,h⟩ := present x hne
    exact h.detected hR hn hm hM hp hroot hx
  simpa only [finrank_pi,Fintype.card_prod,Fintype.card_fin,sq] using
    LinearMap.finrank_le_finrank_of_injective hi

theorem no_large_relation_space (A : Coeffs p V)
    (w : Window p t B.card e J) (c : Cutoffs p B.card e J b R P N M)
    {a ν : ℕ} (ha : a ≤ 4*e*R) (hv : J*e ≤ ν + 4*e^2)
    (hl : (P+1)*ν ≤ 2*R*a + finrank (ZMod p) V)
    (present : ∀ x : V, x ≠ 0 → ∃ s q F, q < R ∧ Presented A x B s q b P N F) :
    False := by
  have hr := relation_rank A c.long c.remainder.symm.le c.short c.char c.roots present
  exact descent_contradiction w c ha hv (hl.trans (Nat.add_le_add_left
    (hr.trans (Nat.mul_le_mul_left _ (by omega))) _))
end Paley

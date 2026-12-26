import PaleyLayers
import Mathlib.Tactic.FieldSimp

/-! Equation (8) embeds the shifted weights in the normalized space.
All scalar cancellations here are in the prime field. -/
namespace Paley.Norm
open Polynomial Finset
variable {p t h a d n i j R J : ℕ} [Fact p.Prime]

/-- Two shifts of the negative binomial diagonal of total degree n. -/
noncomputable def seed (p t a d n : ℕ) : Arr p := fun i j =>
  if i+j = a+d+n ∧ a ≤ i ∧ d ≤ j then
    ↑(t.multichoose (i-a) * t.multichoose (j-d)) else 0

theorem signed_choose (ht : 0 < t) (htp : t ≤ p) (hn : n ≤ p-t) :
    (↑(t.multichoose n) : ZMod p) = (-1)^n * ↑((p-t).choose n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : (↑(n+1) : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    apply mul_left_cancel₀ hne
    have hc : (n+1)*t.multichoose (n+1) = (t+n)*t.multichoose n := by
      rw [Nat.multichoose_eq,Nat.multichoose_eq,mul_comm (n+1)]
      have hc := Nat.add_one_mul_choose_eq (t+n-1) n
      rw [Nat.sub_add_cancel (by omega)] at hc
      rw [show t+(n+1)-1 = t+n by omega,hc]
    have hp := next_choose (K := ZMod p) (p-t) n
    rw [Nat.cast_sub htp,ZMod.natCast_self] at hp
    rw [← Nat.cast_mul,hc,Nat.cast_mul,ih (by omega),Nat.cast_add t,pow_succ]
    linear_combination -((-1 : ZMod p)^n)*hp

theorem seed_mem (ht : 0 < t) (htp : t ≤ p) (hp : p-t+h < p)
    (ha : a ≤ h) (hd : d ≤ h) (hn : a+d+n ≤ p-t) (hr : a+d+n < R) :
    seed p t a d n ∈ space p (p-t+h) R (2*h) := by
  let q := a+d+n
  let A := ratioPoly (ZMod p) (p-t) q h a
  let B := (ratioPoly (ZMod p) (p-t) q h d).comp ((↑q : (ZMod p)[X])-X)
  let D := (↑((p-t+h).descFactorial h) : ZMod p)
  have hD : D ≠ 0 := by
    have hi := unit_factor hp (show (p-t+h).descFactorial h ∣ (p-t+h).factorial from
      ⟨(p-t+h-h).factorial,by rw [mul_comm,Nat.factorial_mul_descFactorial (by omega)]⟩)
    intro he
    have := congrArg (C : ZMod p →+* (ZMod p)[X]) he
    rw [map_zero] at this
    exact hi.ne_zero (by simpa only [D,map_natCast] using this)
  have hg : (A*B).natDegree ≤ 2*h := by
    rw [two_mul]
    apply natDegree_mul_le.trans
    apply Nat.add_le_add (ratio_degree ha)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (ratio_degree hd)
      ((natDegree_sub_le _ _).trans (show max (↑q : (ZMod p)[X]).natDegree X.natDegree ≤ 1 by
        simp))).trans (by rw [mul_one]))
  have he : seed p t a d n =
      C (((-1 : ZMod p)^n) * (D*D)⁻¹) • atom (p-t+h) q (A*B) := by
    funext i j
    simp only [seed,Pi.smul_apply,smul_eq_mul,atom]
    by_cases he : i+j = q
    · have hi : q-j = i := by omega
      have hj : q-i = j := by omega
      have hA := ratio_eval (R := ZMod p) (show q ≤ p-t from hn) (show j ≤ q by omega) ha
      rw [hi] at hA
      have hB := ratio_eval (R := ZMod p) (show q ≤ p-t from hn) (show i ≤ q by omega) hd
      rw [hj] at hB
      have evB : B.eval (j : ZMod p) =
          (ratioPoly (ZMod p) (p-t) q h d).eval (i : ZMod p) := by
        unfold B
        rw [eval_comp,eval_sub,eval_X,eval_natCast,← Nat.cast_sub (by omega),hi]
      rw [ite_eq_left he,← map_mul,eval_mul,evB]
      have hAB : (↑((p-t+h).choose j) : ZMod p) *
          (↑((p-t+h).choose i) * (A.eval ↑j *
            (ratioPoly (ZMod p) (p-t) q h d).eval ↑i)) =
          ((↑((p-t+h).choose i) : ZMod p) * A.eval ↑j) *
          ((↑((p-t+h).choose j) : ZMod p) *
            (ratioPoly (ZMod p) (p-t) q h d).eval ↑i) := by ring
      unfold A at *
      rw [hAB,hA,hB]
      change i+j = a+d+n at he
      by_cases hx : a ≤ i
      · by_cases hy : d ≤ j
        · rw [ite_eq_left ⟨he,hx,hy⟩,ite_eq_left hx,ite_eq_left hy,
            ← map_natCast (C : ZMod p →+* (ZMod p)[X])]
          congr 1
          rw [Nat.cast_mul,signed_choose ht htp (by omega : i-a ≤ p-t),
            signed_choose ht htp (by omega : j-d ≤ p-t)]
          change _ = _ * ((_ * D) * (_ * D))
          have hsg : (-1 : ZMod p)^n = (-1)^(i-a) * (-1)^(j-d) := by
            rw [← pow_add,show i-a+(j-d) = n by omega]
          rw [hsg]
          field_simp
        · simp [hy]
      · simp [hx]
    · simp [show i+j ≠ a+d+n from he, he]
  rw [he]
  exact Submodule.smul_mem _ _ (atom_mem hr hg)

omit [Fact p.Prime] in
theorem lower_seed (p t a d n k : ℕ) (hk : k ≤ d) :
    lower (seed p t a d n) k = seed p t a (d-k) n := by
  funext i j
  simp only [seed,lower]
  simp only [show j+k-d = j-(d-k) by omega,
    show (i+(j+k)=a+d+n ∧ a ≤ i ∧ d ≤ j+k) ↔
      (i+j=a+(d-k)+n ∧ a ≤ i ∧ d-k ≤ j) by omega]

noncomputable def gridL (R : ℕ) (u v : ZMod p) :
    Arr p →ₗ[(ZMod p)[X]] (ZMod p)[X] :=
  (clear R v).comp (LinearMap.pi fun j =>
    (clear R u).comp (LinearMap.pi fun i =>
      (LinearMap.proj j : (ℕ → (ZMod p)[X]) →ₗ[(ZMod p)[X]] (ZMod p)[X]).comp
      (LinearMap.proj i)))

theorem gridL_apply (u v : ZMod p) (D : Arr p) : gridL R u v D = rect R D u v := rfl

theorem seed_grid (ha : a+J ≤ R) (hd : d+J ≤ R) (l : Fin J) (v : Fin 2 → ZMod p) :
    gridL R (v 0) (v 1) (seed p t a d l.val) =
      (X+C (v 0))^(R-a-J) * (X+C (v 1))^(R-d-J) * weight t J l v := by
  simp only [gridL_apply,rect,partialValue,clear_apply,map_neg,sub_neg_eq_add,sum_mul]
  rw [← sum_product',← sum_filter_of_ne (p := fun ij : ℕ × ℕ =>
    ij.2+ij.1 = a+d+l.val ∧ a ≤ ij.2 ∧ d ≤ ij.1) (by
    intro ij _ h; by_contra hh; exact h (by rw [seed,ite_eq_right hh,zero_mul,zero_mul]))]
  rw [weight,mul_sum]
  symm
  apply sum_bij' (fun i _ => (d+(l.val-i),a+i)) (fun ij _ => ij.2-a)
  · intro i hi
    simp only [mem_range,mem_product,mem_filter] at *
    omega
  · rintro ⟨k,m⟩ h
    simp only [mem_range,mem_product,mem_filter] at *
    omega
  · intro i _; simp
  · rintro ⟨k,m⟩ h
    simp only [mem_range,mem_product,mem_filter,Prod.mk.injEq] at *
    omega
  · intro i hi
    have := mem_range.mp hi
    dsimp only
    rw [seed,ite_eq_left (by omega),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
      Nat.multichoose_eq,Nat.multichoose_eq,
      show R-(a+i) = R-a-J+(J-i) by omega,
      show R-(d+(l.val-i)) = R-d-J+(J-(l.val-i)) by omega,
      pow_add _ (R-a-J),pow_add _ (R-d-J)]
    ring

/-- Coefficients of a shift of each power of a label. -/
noncomputable def coeffShift (p i j : ℕ) : (ZMod p)[X] :=
  ((X+C (-X))^i : (ZMod p)[X][X]).coeff j

theorem shift_sum (u : ZMod p) (hi : i < h) :
    (∑ j : Fin h, coeffShift p i j.val * (X+C u)^j.val) = C (u^i) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => coeffShift p i j * (X+C u)^j)]
  have hd : ((X+C (-X))^i : (ZMod p)[X][X]).natDegree < h := by
    rwa [natDegree_pow_X_add_C]
  unfold coeffShift
  rw [← eval_eq_sum_range' hd,eval_pow,eval_add,eval_C,eval_X,map_pow]
  congr 1
  ring

/-- Convert the two label variables of a box to powers of T+u and T+v. -/
theorem translate {e : ℕ} (W : Box p e) :
    ∃ Z : Box p e, ∀ v : Fin 2 → ZMod p, boxValue W v =
      ∑ a, ∑ d, Z a d * (X+C (v 0))^a.val * (X+C (v 1))^d.val := by
  let Z := fun (a d : Fin e) => ∑ i, ∑ j, W i j * coeffShift p i.val a.val *
    coeffShift p j.val d.val
  refine ⟨Z,?_⟩
  intro v
  unfold boxValue
  simp only [map_mul]
  have h (i j : Fin e) : W i j * (C (v 0 ^ i.val) * C (v 1 ^ j.val)) =
      ∑ a : Fin e, ∑ d : Fin e, W i j * coeffShift p i.val a.val *
        coeffShift p j.val d.val * (X+C (v 0))^a.val * (X+C (v 1))^d.val := by
    rw [← shift_sum _ i.isLt,← shift_sum _ j.isLt,sum_mul,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun d _ => by ring
  simp_rw [h]
  conv_rhs => simp only [Z,sum_mul]
  conv_lhs => rw [← sum_product']
  conv_rhs => rw [← sum_product']
  conv_lhs => arg 2; ext; rw [← sum_product']
  conv_rhs => arg 2; ext; rw [← sum_product']
  exact sum_comm
end Paley.Norm

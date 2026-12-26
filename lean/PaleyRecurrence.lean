import PaleyLocal

/-! The two-variable recurrence of Section 3 after clearing the common
denominator. The proof is a finite convolution identity in any commutative
ring. In particular it never divides by either of the two variables. -/
namespace Paley
open Polynomial Finset
namespace Rec
variable {R : Type*} [CommRing R] {J n t : ℕ}

noncomputable def single (t J i : ℕ) (U : R) : R :=
  (t.multichoose i : R)*U^(J-i)

noncomputable def W (t J n : ℕ) (U V : R) : R :=
  ∑ i ∈ range (n+1), single t J i U * single t J (n-i) V

noncomputable def left (t J n : ℕ) (U V : R) : R :=
  ∑ i ∈ range (n+1), (i : R) * single t J i U * single t J (n-i) V

theorem single_step (ht : 0 < t) (hi : n < J) (U : R) :
    U * (↑(n+1) * single t J (n+1) U) = ↑(t+n)*single t J n U := by
  have hc : (n+1)*t.multichoose (n+1) = (t+n)*t.multichoose n := by
    rw [Nat.multichoose_eq,Nat.multichoose_eq,mul_comm (n+1)]
    have h := Nat.add_one_mul_choose_eq (t+n-1) n
    rw [Nat.sub_add_cancel (by omega)] at h
    rw [show t+(n+1)-1 = t+n by omega,h]
  unfold single
  rw [← mul_assoc (↑(n+1) : R),← Nat.cast_mul,hc,Nat.cast_mul,
    show J-n = J-(n+1)+1 by omega,pow_succ U]
  ring

theorem left_step (ht : 0 < t) (hn : n < J) (U V : R) :
    U * left t J (n+1) U V = t * W t J n U V + left t J n U V := by
  unfold left W
  rw [sum_range_succ',Nat.cast_zero,zero_mul,zero_mul,add_zero,mul_sum,mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_add_right,← mul_assoc,single_step ht (by have := mem_range.mp hi; omega),
    Nat.cast_add]
  ring

theorem symm (t J n : ℕ) (U V : R) : W t J n V U = W t J n U V := by
  unfold W
  conv_lhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi)),mul_comm]

theorem split (t J n : ℕ) (U V : R) :
    left t J n U V + left t J n V U = n * W t J n U V := by
  unfold left W
  conv_lhs => rhs; rw [← sum_range_reflect]
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self h,Nat.cast_sub h]
  ring

theorem correction (ht : 0 < t) (hn : n < J) (U V : R) :
    U * left t J n U V + V * left t J n V U =
    (2*(t : R) + ↑(n-1)) * (if n = 0 then 0 else W t J (n-1) U V) := by
  cases n with
  | zero => simp [left]
  | succ n =>
    rw [left_step ht (by omega),left_step ht (by omega),symm t J n U V]
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    linear_combination split t J n U V

theorem recurrence (ht : 0 < t) (hn : n < J) (U V : R) :
    ↑(n+1) * U * V * W t J (n+1) U V =
    ((t : R)+n) * (U+V) * W t J n U V -
    (2*(t : R)+↑(n-1)) * (if n = 0 then 0 else W t J (n-1) U V) := by
  have h := left_step ht hn V U
  rw [symm t J n U V] at h
  linear_combination -(U*V) * split t J (n+1) U V + V * left_step ht hn U V +
    U * h + (U+V) * split t J n U V - correction ht hn U V

theorem weight_formula {p : ℕ} [Fact p.Prime] (j : Fin J) (v : Fin 2 → ZMod p) :
    weight t J j v = W t J j.val (X+C (v 0)) (X+C (v 1)) := by
  unfold weight W
  refine sum_congr rfl fun i _ => ?_
  simp only [single,Nat.multichoose_eq,Nat.cast_mul]
  ring
end Rec
end Paley

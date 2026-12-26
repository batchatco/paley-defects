import PaleyManyConstruction

/-! A numerical upper bound for a single use of (13). The variable
beta is a bound per unit of the smaller cutoff, including the factor
E^(k−2) in the schedule of Section 8. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

variable {s E R L M N A P : ℕ} {β : ℝ}

def cap (k E R : ℕ) := k*R*E^(k-1)

def chargeAt (n k E R P L M A : ℕ) (β : ℝ) : ℝ :=
  (↑(k*R*cap k E R : ℕ) : ℝ) + (↑((R+L-1)/L : ℕ) : ℝ) *
    (↑((k-1)*M*cap (k-1) E M : ℕ) +
     (n : ℝ) * (β * ((M : ℝ) * (M+1) / 2)) +
     ↑(L*(P+1)*(2*E-2-A)^(k-1) : ℕ))

theorem triangular (M : ℕ) :
    (∑ i ∈ range M, ((i+1 : ℕ) : ℝ)) = (M : ℝ) * (M+1) / 2 := by
  induction M with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem sum_control (B : Finset (ZMod p)) (hb : 0 ≤ β)
    (h : ∀ j, B.card < j → j ≤ M → (muDim B s E k j : ℝ) < β * j) :
    (↑(∑ i ∈ range M, muDim B s E k (i+1)) : ℝ) ≤ β * ((M : ℝ)*(M+1) / 2) := by
  rw [Nat.cast_sum,← triangular,mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases he : i+1 ≤ B.card
  · rw [base_case B he,Nat.cast_zero]
    exact mul_nonneg hb (Nat.cast_nonneg _)
  exact (h (i+1) (by omega) (mem_range.mp hi)).le

structure Window (p n s E k R P L N M A : ℕ) : Prop where
  dim : 2 ≤ k
  pos : 1 ≤ E
  cutoff : R < s
  field : s+R < p
  degree : P+(2*E-2) < p
  width : (k-1)*(2*E-2) < n
  block : 0 < L
  early : A ≤ 2*E-2
  room : L+2*N+(k-1)*(2*E-2) ≤ M
  smaller : M < R
  roots : (A+1)*(P+A) < (n-A)*(N-A)

theorem budget (B : Finset (ZMod p)) (w : Window p B.card s E k R P L N M A)
    (hb : 0 ≤ β) (h : ∀ j, B.card < j → j ≤ M →
      (muDim B s E (k-1) j : ℝ) < β * j) :
    (↑(P+1 : ℕ) : ℝ) * ↑(muDim B s E k R) ≤ chargeAt B.card k E R P L M A β := by
  have hd := descent B w.dim w.cutoff w.field w.degree w.width w.block w.early w.room
    w.smaller w.roots
  have ht : aDim p s E k R ≤ cap k E R := by
    have hc := aDim_bound (p := p) (s := s) (R := R) (show 0 < k by have := w.dim; omega) w.pos
    exact hc.1.trans hc.2
  have hu : aDim p s E (k-1) M ≤ cap (k-1) E M := by
    have hc := aDim_bound (p := p) (s := s) (R := M) (show 0 < k-1 by have := w.dim; omega) w.pos
    exact hc.1.trans hc.2
  rw [← Nat.cast_mul]
  apply (Nat.cast_le (α := ℝ)).mpr hd |>.trans
  unfold chargeAt
  rw [Nat.cast_add,Nat.cast_mul ((R+L-1)/L),Nat.cast_add (_ + B.card * _),
    Nat.cast_add ((k-1)*M*_ : ℕ),Nat.cast_mul B.card]
  have hz := sum_control B hb h
  gcongr

end
end Paley.Raise

import PaleySharpCutoff

/-! Separate the eventual scalar inequalities from the finite descent. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}
open Real
variable {i I : ℕ}

structure Ready (δ τ a g z : ℝ) (i : ℕ) : Prop where
  pos : 0 < z
  move : 4*τ ≤ δ*z
  contract : log 40 ≤ (1-a-6*τ*g)*z
  start : fracAt z ≤ 1/8
  dim : 64*((i:ℝ)+1)^2 ≤ δ*exp ((a-1/2)*z)
  narrow : 256 ≤ δ*exp ((1-a)*z)
  layers : exp (-δ*i) ≤ δ*fracAt z

theorem Ready.room (r : Rates δ τ a g) (b : Ready δ τ a g z i)
    (hi : 1 ≤ i) (he : z+1 ≤ δ*E) (hn : (E:ℝ)*exp z ≤ n) (hr : n < R) :
    SharpRoom n (i+1) E R (scaleK a z) δ (fracAt z) := by
  have hz := b.pos
  have hd := r.eps
  have ht : 0 < fracAt z := exp_pos _
  obtain ⟨_,hl,hu⟩ := scaleK_bounds r.positive.2.1 hz.le
  have hE : 0 < E := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,mul_zero] at he
    linarith
  refine ⟨by omega,hE,hr,hd,r.small,ht,by linarith [b.start],by linarith,?_,?_,?_⟩
  · push_cast
    apply b.dim.trans
    rw [show (a-1/2)*z = -(z/2)+a*z by ring,exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (mul_nonneg hd.le ht.le)
  · have h := mul_le_mul_of_nonneg_right b.narrow (exp_pos (a*z)).le
    rw [mul_assoc δ,← exp_add,show (1-a)*z+a*z = z by ring] at h
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg E),
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg E),mul_le_mul_of_nonneg_left hn hd.le]
  · rw [Nat.add_sub_cancel]
    apply le_trans _ b.layers
    rw [mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith [r.small]) (by linarith [add_one_le_exp (-δ)]) _

end
end Paley.Raise

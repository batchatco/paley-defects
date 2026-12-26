import PaleyCliquePower

/-! An explicit family tending to the cube-root exponent. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

theorem scale_constant (hd : 1 ≤ d) : scaleFactor d*2^d ≤ 2^(41*d) := by
  have hb : 16*factor d*2^(3*d-1) ≤ 2^(20*d) := by
    unfold factor
    calc
      _ ≤ 16*(256*(2^d)^2*8*32768^(d-1))*2^(3*d-1) := by
        gcongr
        exact Nat.lt_two_pow_self.le
      _ = 2^(4+(8+d*2+3+15*(d-1))+(3*d-1)) := by
        simp only [pow_add,pow_mul]
        ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine (Nat.mul_le_mul_right (2^d) (Nat.pow_le_pow_left hb 2)).trans ?_
  rw [← pow_mul,← pow_add,show 20*d*2+d = 41*d by omega]

variable {A : Finset (ZMod p)}

theorem clique_explicit (hp : p ≠ 2) (hd : 1 ≤ d)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    A.card^(3*d-1) ≤ (2^(41*d))^(3*d-1)*p^d :=
  (clique_power hp hd hc).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (scale_constant hd) _))

omit [Fact p.Prime] in
theorem absorb_constant (hd : 1 ≤ d) (hp : 2^(246*d^2) ≤ p) :
    ((2^(41*d))^(3*d-1)*p^d)^(3*d) ≤ (p^(d+1))^(3*d-1) := by
  have h : 41*d*(3*d-1)*(3*d) ≤ 246*d^2*(2*d-1) := by
    have hl : 3*d-1 ≤ 2*(2*d-1) := by omega
    linarith only [Nat.mul_le_mul_left (123*d^2) hl]
  have hx : d*(3*d)+(2*d-1) = (d+1)*(3*d-1) := by
    have hs := congrArg (fun x : ℕ => (d+1)*x) (show 3*d-1+1 = 3*d by omega)
    linarith only [hs,show 2*d-1+1 = 2*d by omega]
  have hl := Nat.pow_le_pow_left hp (2*d-1)
  rw [← pow_mul] at hl
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← hx,pow_add,mul_comm]
  rw [mul_assoc (41*d)] at h
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans hl)

theorem clique_threshold (hp : p ≠ 2) (hd : 1 ≤ d) (hl : 2^(246*d^2) ≤ p)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    A.card^(3*d) ≤ p^(d+1) := by
  apply (Nat.pow_le_pow_iff_left (show 3*d-1 ≠ 0 by omega)).mp
  rw [← pow_mul,mul_comm (3*d) (3*d-1),pow_mul]
  exact (Nat.pow_le_pow_left (clique_explicit hp hd hc) (3*d)).trans (absorb_constant hd hl)

end
end Paley.Raise

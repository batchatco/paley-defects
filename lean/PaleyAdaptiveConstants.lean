import PaleyAdaptiveGap
import PaleyCliqueLog

/-! Bounds in powers of two for all the constants in the iteration. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}

def penalty (H : ℕ) := 2^(57*H+26)

theorem layers_upper (hH : 1 ≤ H) : layers H ≤ 2^(2*H+1) := by
  have hh := @Nat.lt_two_pow_self (H-1)
  have h1 : H ≤ 2^(H-1) := by omega
  have h2 := Nat.pow_le_pow_left h1 2
  have h3 : 4*H^2 ≤ 2^(2*H) := by
    have he : 2*H = (H-1)*2+2 := by omega
    rw [he,pow_add,pow_mul]
    linarith only [h2]
  unfold layers rounds
  rw [pow_succ 2 (2*H)]
  have : 0 < 2^(2*H) := by positivity
  omega

theorem reserve_upper (hH : 1 ≤ H) : reserve H ≤ 2^(21*H+12) := by
  unfold reserve loss
  calc
    _ ≤ 256*(2^(2*H+1))^2*(4*131072^H) := by
      gcongr
      exact layers_upper hH
    _ = _ := by
      rw [show 21*H+12 = 8+(2*H+1)*2+(2+17*H) by omega]
      rw [pow_add 2 (8+_),pow_add 2 8,pow_mul 2 (2*H+1),pow_add 2 2,pow_mul 2 17]
      rfl

theorem overhead_upper (hH : 1 ≤ H) : overhead H ≤ 2^(55*H+24) := by
  unfold overhead
  calc
    _ ≤ 2048*2^(21*H+12)*2^(2*H+1)*2^(32*H) := by
      gcongr
      · exact reserve_upper hH
      · exact layers_upper hH
    _ = _ := by
      rw [show 55*H+24 = 11+(21*H+12)+(2*H+1)+32*H by omega]
      rw [pow_add 2 (11+_+_),pow_add 2 (11+_),pow_add 2 11]
      rfl

theorem penalty_bounds (hH : 1 ≤ H) :
    overhead H ≤ penalty H ∧ gapFactor H ≤ penalty H ∧
    (128*reserve H)^2 < penalty H := by
  unfold penalty gapFactor
  refine ⟨(overhead_upper hH).trans (Nat.pow_le_pow_right (by decide) (by omega)),?_,?_⟩
  · calc
      _ ≤ 2*2^(2*H+1)*2^(55*H+24) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (layers_upper hH)) (overhead_upper hH)
      _ = _ := by rw [show 57*H+26 = 1+(2*H+1)+(55*H+24) by omega]; simp only [pow_add,pow_one]
  · calc
      _ ≤ (128*2^(21*H+12))^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (reserve_upper hH)) _
      _ = 2^((7+(21*H+12))*2) := by rw [pow_mul,pow_add 2 7]; rfl
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

end
end Paley.Raise

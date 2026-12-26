import PaleyFixedWindow

/-! The strict saving at one descent step, with all divisions cleared. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}

theorem charge_integer {B : ℕ} (hk : 2 ≤ k) (he : 1 ≤ E) (hq : 2 ≤ q)
    (hK : 256*k^2*D ≤ K) (hn : n ≤ 256*K*E*q)
    (hb : B*M^2*q ≤ 36*R^2) (hm : 0 < M) (hr : 0 < R) :
    2*32768*D*(k*R*cap k E R + B*((k-1)*M*cap (k-1) E M)) +
      B*n*E^(k-2)*(M*(M+1)) < 2*32768*(K*R+1)*(R*E^(k-1)) := by
  have h1 := Nat.mul_le_mul_right (R^2*E*E^(k-2)) hK
  have ha : 256*(k-1)^2*D ≤ K*E*q := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega : 0 < q))
    apply le_trans _ (Nat.le_mul_of_pos_right _ he)
    exact le_trans (by gcongr; omega) hK
  have h2 := Nat.mul_le_mul_right (B*M^2*E^(k-2)) ha
  have h3 := Nat.mul_le_mul_left (K*E*E^(k-2)) hb
  have h4 := Nat.mul_le_mul_right (B*E^(k-2)) (Nat.mul_le_mul hn
    (show M*(M+1) ≤ 2*M^2 by nlinarith))
  have hz : 0 < R*E*E^(k-2) := by positivity
  have ht : 0 ≤ K*R^2*E*E^(k-2) := Nat.zero_le _
  unfold cap
  rw [show k-1-1 = k-2 by omega, show E^(k-1) = E*E^(k-2) by
    rw [← pow_succ',show k-2+1 = k-1 by omega]]
  linarith only [h1,h2,h3,h4,hz,ht]


theorem fixed_saving (hk : 2 ≤ k) (he : 1 ≤ E) (hq : 2 ≤ q) (hd : 0 < D)
    (hK : 256*k^2*D ≤ K) (hn : n ≤ 256*K*E*q)
    (hb : (R+L-1)/L*M^2*q ≤ 36*R^2) (hm : 0 < M) (hr : 0 < R) :
    chargeAt n k E R (K*R) L M (2*E-2) ((E : ℝ)^(k-2)/(32768*D)) <
      (↑(K*R+1 : ℕ) : ℝ) * ((R : ℝ) * (E : ℝ)^(k-1) / D) := by
  have hs := (Nat.cast_lt (α := ℝ)).mpr (charge_integer hk he hq hK hn hb hm hr)
  unfold chargeAt
  rw [Nat.sub_self,zero_pow (show k-1 ≠ 0 by omega),mul_zero]
  push_cast at hs ⊢
  field_simp
  linarith only [hs]

end
end Paley.Raise

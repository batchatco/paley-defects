import PaleyAdaptivePlan

/-! A uniform bound on the increase of the separate degree in 4H² steps. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}

theorem adaptive_growth (hH : 0 < H) : (H+2)^H ≤ 16*H^H := by
  have hu : Real.exp 2 ≤ 16 := by
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    have h' := pow_le_pow_left₀ (Real.exp_pos _).le h 4
    rw [← Real.exp_nat_mul] at h'
    norm_num at h'
    exact h'
  have hb := Real.add_one_le_exp (2/(H:ℝ))
  have ha : (H:ℝ)+2 ≤ Real.exp (2/(H:ℝ))*H := by
    have h := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg H)
    rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul,add_comm] at h
    exact h
  have h := pow_le_pow_left₀ (by positivity) ha H
  rw [mul_pow,← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity)] at h
  exact_mod_cast (h.trans (mul_le_mul_of_nonneg_right hu (by positivity)))

def rounds (H : ℕ) := 4*H^2
def layers (H : ℕ) := rounds H + 1
def reserve (H : ℕ) := 256*(layers H)^2*loss H
def overhead (H : ℕ) := 2048*reserve H*layers H*2^(32*H)

theorem adaptive_room {y : ℕ} (hH : 1 ≤ H) (hn : overhead H*y ≤ n) :
    roomFor n (reserve H) (2*layers H*y) (2^(16*H)) H (rounds H) := by
  have hg : (H+2)^rounds H ≤ 2^(16*H)*H^rounds H := by
    have hh := Nat.pow_le_pow_left (adaptive_growth hH) (4*H)
    rw [mul_pow,← pow_mul,← pow_mul H,show H*(4*H) = rounds H by unfold rounds; ring,
      show (16:ℕ)^(4*H) = 2^(16*H) by rw [show 16*H = 4*(4*H) by ring,pow_mul 2]; rfl] at hh
    exact hh
  unfold roomFor
  apply le_trans (Nat.mul_le_mul_left _ hg)
  apply le_trans _ (Nat.mul_le_mul_right _ hn)
  unfold overhead
  rw [show 32*H = 16*H+16*H by omega,pow_add]
  exact le_of_eq (by ring)

theorem adaptive_length {y : ℕ} (hy : y ≤ 2^(64*H^3)) (hn : 3*y ≤ n) :
    3*(y*y) ≤ n*(2^(16*H))^rounds H := by
  rw [← pow_mul,show 16*H*rounds H = 64*H^3 by unfold rounds; ring,← mul_assoc]
  exact Nat.mul_le_mul hn hy


theorem loss_lower (hH : 1 ≤ H) : 8 ≤ loss H := by
  have := Nat.pow_le_pow_right (by decide : 0 < 131072) hH
  rw [pow_one] at this
  unfold loss
  omega

theorem layers_pos (H : ℕ) : 1 ≤ layers H := Nat.succ_pos _

theorem reserve_lower (H : ℕ) : 256*layers H^2 ≤ reserve H :=
  Nat.le_mul_of_pos_right _ (loss_pos H)

theorem overhead_lower (H : ℕ) : 2048*reserve H ≤ overhead H :=
  (Nat.le_mul_of_pos_right _ (layers_pos H)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem layers_lower (H : ℕ) : H ≤ layers H := by
  unfold layers rounds
  nlinarith [Nat.zero_le ((H-1)^2)]

theorem room_numeric {y : ℕ} (hd : 1 ≤ d) (hK : 256*d^2 ≤ K)
    (hy : 128*K < y) (hn : 2048*K*y ≤ n) :
    d*(2*d*y) ≤ y*y ∧ 8*(2*d*y) ≤ y*y ∧ 3*y ≤ n ∧ y ≤ 2*d*y := by
  have ht : 3 ≤ 2048*K := by nlinarith
  refine ⟨?_,?_,(Nat.mul_le_mul_right y ht).trans hn,Nat.le_mul_of_pos_left _ (by omega)⟩
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end
end Paley.Raise

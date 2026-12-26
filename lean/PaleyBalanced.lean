import TwoCheck

namespace Paley.Raise
open Real Finset

theorem balanced_inputs {d : ℕ} {η t m : ℝ} (hd : 2 ≤ d) (he : 0 < η) (ht : 1 ≤ t)
    (hm : t^((d:ℝ)/(3*d-1)+η) ≤ m) :
    t^(1+η) ≤ m*m^d ∧ t^((d:ℝ)+η) ≤ m^(2*d-1)*m^d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have ht' : 0 < t := by linarith
  have h1 : 0 < 3*(d:ℝ)-1 := by linarith
  have h2 : (1:ℝ) ≤ (d:ℝ)/(3*d-1)*(d+1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h1]
    nlinarith [sq_nonneg ((d:ℝ)-1)]
  have h3 : (d:ℝ)/(3*d-1)*(3*d-1) = d := div_mul_cancel₀ _ h1.ne'
  constructor
  · rw [← pow_succ']
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm (d+1))
    rw [← rpow_mul_natCast (by positivity)]
    apply rpow_le_rpow_of_exponent_le ht
    push_cast
    linarith only [h2,mul_pos (by positivity : (0:ℝ)<d) he]
  · rw [← pow_add]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm (2*d-1+d))
    rw [← rpow_mul_natCast (by positivity)]
    apply rpow_le_rpow_of_exponent_le ht
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith only [h3,mul_le_mul_of_nonneg_right hd' he.le,he]

theorem printed_two_balanced {d : ℕ} {η : ℝ} (hd : 2 ≤ d) (he : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∃ T : ℕ, ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p))
    (G : Subgroup (ZMod p)ˣ) (u : ZMod p → (ZMod p)ˣ),
    let m : ℝ := A.card
    let t : ℝ := Nat.card G
    G ≠ ⊤ → T ≤ Nat.card G → A.card = B.card →
    t^((d:ℝ)/(3*d-1)+η) ≤ m → m ≤ √t →
    K*(m*m)*(m*m/t)^(1/((d:ℝ)-1)) ≤ (defect A B G u:ℝ) := by
  obtain ⟨K,hk,T,h⟩ := printed_two hd he
  refine ⟨K,hk,T,?_⟩
  intro p hp A B G u m t hg ht hA hm hu
  have hv : 1 ≤ t := by
    unfold t
    exact_mod_cast (Nat.card_pos : 0 < Nat.card G)
  obtain ⟨h1,h2⟩ := balanced_inputs hd he hv hm
  have hx := h p A B G u hg ht
  rw [← hA] at hx
  exact hx (by rw [← sq];exact (le_sqrt (by positivity) (by positivity)).mp hu) h1 h2

end Paley.Raise

import PaleyAdaptiveRoom

/-! Sufficient numerical hypotheses for (4) and (5) with a cube-root
logarithmic overhead. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}

theorem plan_schedule {i : ℕ} (hH : 1 ≤ H) (he : 1 ≤ e)
    (hE : H ≤ E) (hK : 256*(i+1)^2*loss H ≤ K)
    (hq : 1 ≤ q) (hn : roomFor n K E q H i)
    (ht : 2*t ≤ p) (hp : 4*K*J < t)
    (hs : 2*(i+1)*e ≤ E) (hj : 8*E ≤ J) (hr : (i+1)*E ≤ J)
    (hl : 3*J ≤ n*q^i) :
    Schedule p n t (i+1) e J E := by
  have hd := loss_lower hH
  have hk : 1 ≤ K := (show 0 < 256*(i+1)^2*loss H by positivity).trans_le hK
  have he' : e ≤ E := (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*(i+1))).trans hs
  have hn' := room_start hH hn
  have hE' : E ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < 128*K)).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < 8*q)).trans hn')
  have h1 : J ≤ K*J := Nat.le_mul_of_pos_left _ hk
  rw [mul_assoc] at hp
  have h2 := Nat.mul_le_mul_left K (show 2*J+(i+1)*E ≤ 3*J by omega)
  rw [← mul_assoc,mul_comm K 3,mul_assoc] at h2
  have hh := adaptive_plan (p := p) (s := p-t+(E-1)) (R := 2*J+(i+1)*E)
    hH hE hq hK hn (by omega) (by omega) (by omega) (by omega) (by omega)
  apply schedule_of_fraction (by omega) he (he'.trans hE') (by omega) (by omega) he'
    (by omega) (by omega) hs hj hr (θ := 1/↑(loss H))
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
  · change Plan _ _ _ _ _ _ (1/(loss H:ℝ)*↑(2*J+(i+1)*E : ℕ)*(E:ℝ)^i)
    convert hh using 1
    ring

theorem cube_schedule {y : ℕ} (hH : 1 ≤ H) (hy : 128*reserve H < y)
    (hu : y ≤ 2^(64*H^3)) (hn : overhead H*y ≤ n)
    (ht : 2*t ≤ p) (hp : 4*reserve H*(y*y) < t) :
    Schedule p n t (layers H) y (y*y) (2*layers H*y) := by
  obtain ⟨hr,hj,hn',he⟩ := room_numeric (layers_pos H) (reserve_lower H) hy
    ((Nat.mul_le_mul_right _ (overhead_lower H)).trans hn)
  have hE : H ≤ 2*layers H*y :=
    (layers_lower H).trans ((show layers H ≤ 2*layers H by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  exact plan_schedule (i := rounds H) hH (by omega) hE le_rfl (show 0 < 2^(16*H) by positivity)
    (adaptive_room hH hn) ht hp le_rfl hj hr (adaptive_length hu hn')

end
end Paley.Raise

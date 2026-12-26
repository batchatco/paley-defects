import PaleyFixedPlan

/-! Explicit schedules for the quadratic character. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}

theorem fixed_schedule (hd : 1 ≤ d) (he : 0 < e) (hq : 2 ≤ q)
    (hK : 256*d^2*8*32768^(d-1) ≤ K)
    (hn : 128*K*E*q ≤ n) (hu : n ≤ 256*K*E*q)
    (hs : 2*d*e ≤ E) (hj : 8*E ≤ J) (hr : d*E ≤ J)
    (ht : 3*J ≤ n*q^(d-1)) (hp : 16*K*J < p) :
    Schedule p n ((p-1)/2) d e J E := by
  have h1 : 1 ≤ K := (show 0 < 256*d^2*8*32768^(d-1) by positivity).trans_le hK
  have h2 : e ≤ E := (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*d)).trans hs
  have h3 : e ≤ n := h2.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 128*K)).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < q)).trans hn))
  have h4 : J ≤ K*J := Nat.le_mul_of_pos_left _ h1
  rw [mul_assoc] at hp
  have h5 := Nat.mul_le_mul_left K (show 2*J+d*E ≤ 3*J by omega)
  rw [← mul_assoc,mul_comm K 3,mul_assoc] at h5
  apply schedule_of_fraction hd he h3 (by omega) (by omega) h2 (by omega)
    (by omega) hs hj hr (θ := 1/8) le_rfl
  have hh := fixed_plan (p := p) (s := p-(p-1)/2+(E-1)) (R := 2*J+d*E)
    hd (he.trans_le h2) (by decide : 0 < 8) hq hK hn hu (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [Nat.cast_ofNat] at hh
  convert hh using 1
  ring

def factor (d : ℕ) := 256*d^2*8*32768^(d-1)

theorem factor_lower : 256*d^2 ≤ factor d := by
  unfold factor
  exact (Nat.le_mul_of_pos_right _ (by decide : 0 < 8)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))


theorem power_schedule {y : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) (he : e = q^(d-1))
    (hy : y = q^d) (hK : K = factor d) (hn : n = 256*K*d*y)
    (hw : K ≤ y) (hp : 16*K*(y*e) < p) :
    Schedule p n ((p-1)/2) d e (y*e) (2*d*e) := by
  have hk : 256*d^2 ≤ K := hK ▸ factor_lower
  have he' : 0 < e := by rw [he]; positivity
  have ht : e*q = y := by rw [he,hy,← pow_succ,show d-1+1 = d by omega]
  have h1 : 256*K*d*y = 128*K*(2*d*e)*q := by rw [← ht]; ring
  have h2 : 3 ≤ 256*K*d := by
    have := Nat.le_mul_of_pos_right (256*K) hd
    nlinarith
  refine fixed_schedule hd he' hq (by rw [hK]; exact le_rfl) (by rw [hn,h1])
    ?_ le_rfl ?_ ?_ ?_ hp
  · rw [hn,h1]
    gcongr
    decide
  · have hb : 8*(2*d) ≤ y := by nlinarith
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hb
  · have hb : d*(2*d) ≤ y := by nlinarith
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hb
  · rw [hn,← he,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)

end
end Paley.Raise

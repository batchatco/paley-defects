import PaleyDense

open Real Finset
open scoped Classical
namespace Paley.Raise
noncomputable section
variable {m n t p k d : ℕ} {r c ε η : ℝ}

theorem small_cube (_hc : 0 < c) (he : 0 < ε) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X ≥ X₀, c*X^(1/3:ℝ) ≤ ε*X := by
  refine ⟨(max 1 (c/ε))^3,by positivity,?_⟩
  intro X hx
  let y := X^(1/3:ℝ)
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hy : 0 < y := by unfold y; positivity
  have hy3 : y^3 = X := by
    unfold y
    rw [show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num,
      rpow_inv_natCast_pow hx'.le (by decide)]
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp
    ((pow_le_pow_iff_left₀ (by positivity) hy.le (by decide : 3 ≠ 0)).mp (hx.trans_eq hy3.symm))
  have h := (div_le_iff₀ he).mp (h₂.trans (show y ≤ y^2 by nlinarith))
  change c*y ≤ _
  rw [← hy3]
  linarith only [mul_le_mul_of_nonneg_right h hy.le]

theorem printed_three_power (hk : 2 ≤ k) (hr : 0 < r) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ = k →
      ∀ A B : Finset (ZMod p), (p:ℝ)^(1/3+r) ≤ A.card → (p:ℝ)^(1/3+r) ≤ B.card →
       (p:ℝ)^(-ε) ≤ ((A.card:ℝ)*B.card - ∑ a ∈ A, ‖∑ b ∈ B, χ (a+b)‖) /
            ((A.card:ℝ)*B.card) := by
  obtain ⟨N,hN⟩ := character_asymptotic (by omega : 1 ≤ k)
    (show 1/3 < 1/3+r by linarith) (by norm_num : (399/50:ℝ) < 8)
  obtain ⟨X,_,hX⟩ := small_cube (by norm_num : (0:ℝ) < 8) he
  obtain ⟨M,hM⟩ := exists_nat_gt (exp X)
  refine ⟨max N M,?_⟩
  intro p hp hn χ ho A B ha hb
  have h : χ ≠ 1 := by intro h; rw [h,orderOf_one] at ho; omega
  have ht := hN p (le_of_max_le_left hn) χ (by rw [← ho,pow_orderOf_eq_one]) h A B ha hb
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have h1 := lt_of_lt_of_le (by positivity : (0:ℝ) < (p:ℝ)^(1/3+r)) ha
  have h2 := lt_of_lt_of_le (by positivity : (0:ℝ) < (p:ℝ)^(1/3+r)) hb
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht
  rw [rpow_def_of_pos hp',exp_le_exp]
  have hh := hX (log p) ((le_log_iff_exp_le hp').mpr
    (hM.le.trans (Nat.cast_le.mpr (le_of_max_le_right hn))))
  unfold logRoot
  linarith

theorem size_logs {m n t : ℝ} (hd : 2 ≤ d) (hm : 0 < m) (hn : 0 < n)
    (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    (ht : m*n ≤ t) (ha : t^(1+η) ≤ m*n^d)
    (hb : t^((d:ℝ)+η) ≤ m^(2*d-1)*n^d) :
    η/d*log t ≤ log n ∧ η/d*log t ≤ log (m^2*n/t) ∧ η/d*log t ≤ log m := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have dp : (0:ℝ) < d := by positivity
  have ht' := log_le_log (by positivity) ht
  have ha' := log_le_log (by positivity) ha
  have hb' := log_le_log (by positivity) hb
  rw [log_mul hm.ne' hn.ne'] at ht'
  rw [log_rpow hp,log_mul hm.ne' (by positivity),log_pow] at ha'
  rw [log_rpow hp,log_mul (by positivity) (by positivity),log_pow,log_pow,
      Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hb'
  have h : η/d*log t ≤ log (m^2*n/t) := by
    rw [log_div (by positivity) hp.ne',log_mul (by positivity) hn.ne',log_pow,
        div_mul_eq_mul_div,div_le_iff₀ dp]
    push_cast
    linarith only [hb',log_nonneg hm1]
  refine ⟨?_,h,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ dp]
    linarith only [ha',ht',log_nonneg hn1]
  · rw [log_div (by positivity) hp.ne',log_mul (by positivity) hn.ne',log_pow] at h
    push_cast at h
    linarith only [ht',h]
end
end Paley.Raise

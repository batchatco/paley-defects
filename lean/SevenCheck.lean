import PaleyTest
open Real Finset
open scoped Classical
namespace Paley.Barrier
noncomputable section
variable {N h n m d J p : ℕ} {μ δ γ η : ℝ}

open Filter
set_option maxHeartbeats 600000 in
theorem printed_seven (hg : 0 < γ) (hg' : γ < 1/2) (he : 0 < η) (he' : η < 1/2) :
    ∀ᶠ p : ℕ in atTop, let N := ⌈(p:ℝ)^γ⌉₊
      ∃ a : Board N, |(∑ i, ∑ j, sign (a i j))/(N:ℝ)^2 - (1/2-η)| ≤ 1/log p ∧
      Blocked a ((p-1)/2) ∧ Blocked (Function.swap a) ((p-1)/2) := by
  have hlog : Tendsto (fun p : ℕ => log p) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (1/η),hlog.eventually (Raise.exp_dominates hg 2000 3),
    hlog.eventually (Raise.exp_dominates (show 0 < 1-2*γ by linarith) 2000 3)]
    with p hp hx hy hz hw
  intro N
  let x := log p
  let h := ⌈100*x^3⌉₊
  let δ := 1/x
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have dp : 0 < δ := by unfold δ; positivity
  have du : δ ≤ 1 := (div_le_one xp).mpr hx
  have de : δ ≤ η := (div_le_iff₀ xp).mpr (by linarith only [(div_le_iff₀ he).mp hy])
  have hl : 100*x^3 ≤ (h:ℝ) := Nat.le_ceil _
  have x3 : 1 ≤ x^3 := one_le_pow₀ hx
  have hh : 2 ≤ h := by exact_mod_cast (show (2:ℝ) ≤ h by linarith)
  have hu : (h:ℝ) ≤ 101*x^3 := by
    have : (h:ℝ) < 100*x^3+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
  have pp : (0:ℝ) < p := by linarith
  have hN : (p:ℝ)^γ ≤ N := Nat.le_ceil _
  have hN' : (N:ℝ) ≤ 2*(p:ℝ)^γ := by
    have hv : (N:ℝ) < (p:ℝ)^γ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hv,one_le_rpow (show (1:ℝ) ≤ p by linarith) hg.le]
  have hn : h ≤ N := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ hN
    rw [rpow_def_of_pos pp,mul_comm]
    change 2000*x^3 ≤ exp (γ*x) at hz
    linarith only [hu,hz,x3]
  have ht : h*N^2 ≤ (p-1)/2 := by
    have ht' : 4*(h:ℝ)*N^2 ≤ p := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN' 2
      have h2 : 16*(h:ℝ) ≤ exp ((1-2*γ)*x) := by
        change 2000*x^3 ≤ exp ((1-2*γ)*x) at hw
        linarith only [hu,hw,x3]
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ((p:ℝ)^γ))
      rw [rpow_def_of_pos pp,← exp_nat_mul,← exp_add] at h3
      rw [rpow_def_of_pos pp] at h1
      rw [show (1-2*γ)*x+↑(2:ℕ)*(log p*γ) = log p by unfold x; push_cast;ring,
        exp_log pp] at h3
      rw [exp_nat_mul] at h3
      linarith only [h3,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) h)]
    have ht'' : 4*h*N^2 ≤ p := by exact_mod_cast ht'
    rw [mul_assoc] at ht''
    omega
  have hbound : 32*log (2*N) < h*δ^2 := by
    have h1 : (p:ℝ)^γ ≤ p := rpow_le_self_of_one_le (by linarith) (by linarith)
    have h2 : 2*(N:ℝ) ≤ (p:ℝ)^2 := by nlinarith
    have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h3 := log_le_log (by positivity) h2
    rw [log_pow] at h3
    push_cast at h3
    unfold δ
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)]
    change log (2*N) ≤ 2*x at h3
    linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg x),x3,hl]
  obtain ⟨a,ha⟩ := random_box (show 0 ≤ 1/2-η by linarith) (by linarith)
    dp du (by omega) (by omega) hbound
  have hb : 1/2-η+δ ≤ 1/2 := by linarith
  refine ⟨a,?_,ha.blocked (by linarith) hb hh hn ht,
    ha.transpose.blocked (by linarith) hb hh hn ht⟩
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [div_sub' (by positivity),mul_comm ((N:ℝ)^2),abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)^2),div_le_iff₀ (by positivity)]
  exact ha.mean hn

end
end Paley.Barrier

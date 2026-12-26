import PaleySharpTrim

/-! A single trimmed size covers both the fixed-order and clique applications. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}
open Real
variable {i I : ℕ}
open Filter
variable {b c C U Y : ℝ}

variable {γ : ℝ}

def trimSize (γ b Y : ℝ) := ⌈exp (γ*Y^3+b*Y)⌉₊

theorem size_conditions (hg : 1/3 ≤ γ) (hu : γ < 1/2) (hb : 0 ≤ b)
    (hs : 1/3 < γ ∨ C ≤ 3*b)
    (hk : 1 ≤ k) :
    ∀ᶠ Y : ℝ in atTop, ∀ p t : ℕ, exp (Y^3) = (p:ℝ) → p ≤ 2*k*t → 2*t ≤ p →
      let n := trimSize γ b Y
      0 < n ∧ n^2 ≤ t ∧ (t:ℝ) ≤ (n:ℝ)^2*exp ((1-2*γ)*Y^3) ∧
        exp (C*Y) ≤ n ∧ exp (C*Y)*t ≤ (n:ℝ)^3 := by
  have h0 : 0 < γ := by linarith
  have h1 : 0 < 1-2*γ := by linarith
  have hh : ∀ᶠ Y : ℝ in atTop, C*Y ≤ (3*γ-1)*Y^3+3*b*Y := by
    rcases hs with hs|hs
    · filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (C/(3*γ-1))]
        with Y hy hy'
      have ht := (div_le_iff₀ (by linarith : 0 < 3*γ-1)).mp hy'
      have ht' : C ≤ Y^2*(3*γ-1) := ht.trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))
      linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ Y by linarith),
        mul_nonneg hb (show 0 ≤ Y by linarith)]
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with Y hy
      linarith only [mul_le_mul_of_nonneg_right hs hy,
        mul_nonneg (show 0 ≤ 3*γ-1 by linarith) (pow_nonneg hy 3)]
  filter_upwards [hh,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (C/γ),
    eventually_ge_atTop ((log (8*k)+2*b)/(1-2*γ))]
    with Y hy hY hC hK
  intro p t hP ht hp n
  let u := γ*Y^3+b*Y
  have hv : 1 ≤ exp u := one_le_exp (by unfold u; positivity)
  have hL : exp u ≤ (n:ℝ) := Nat.le_ceil _
  have hU : (n:ℝ) ≤ 2*exp u := by
    change (↑⌈exp u⌉₊:ℝ) ≤ _
    linarith only [hv,Nat.ceil_lt_add_one (exp_pos u).le]
  have htn : (t:ℝ) ≤ exp (Y^3) := by rw [hP]; exact_mod_cast (show t ≤ p by omega)
  have hy0 : 0 ≤ Y := by linarith
  have hkk : 0 ≤ log (8*(k:ℝ)) := log_nonneg (by exact_mod_cast (show 1 ≤ 8*k by omega))
  have hcut : log (8*(k:ℝ))+2*u ≤ Y^3 := by
    have hK' := (div_le_iff₀ h1).mp hK
    have hK'' := hK'.trans (mul_le_mul_of_nonneg_right
      (show Y ≤ Y^2 by nlinarith) h1.le)
    unfold u
    linarith only [mul_le_mul_of_nonneg_right hK'' hy0,
      mul_le_mul_of_nonneg_left hY hkk]
  have hC' := (div_le_iff₀ h0).mp hC
  have hCn : C*Y ≤ u := by
    have h2 := hC'.trans (mul_le_mul_of_nonneg_right (show Y ≤ Y^2 by nlinarith) h0.le)
    unfold u
    linarith only [mul_le_mul_of_nonneg_right h2 hy0,mul_nonneg hb hy0]
  refine ⟨?_,?_,?_,(exp_le_exp.mpr hCn).trans hL,?_⟩
  · have hpos : (0:ℝ) < n := (exp_pos _).trans_le hL
    exact_mod_cast hpos
  · have h := exp_le_exp.mpr hcut
    rw [exp_add,exp_log (by positivity),hP,show (2:ℝ)*u = (↑(2:ℕ):ℝ)*u by norm_num,
      exp_nat_mul] at h
    have h' : (p:ℝ) ≤ 2*k*(t:ℝ) := by exact_mod_cast ht
    have hb' : (n:ℝ)^2 ≤ t := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*(k:ℝ) by positivity)
      linarith only [h,h',mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg n) hU 2) (Nat.cast_nonneg k)]
    exact_mod_cast hb'
  · apply htn.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hL 2)
      (exp_pos _).le)
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    push_cast
    unfold u
    linarith only [mul_nonneg hb hy0]
  · apply le_trans (mul_le_mul_of_nonneg_left htn (exp_pos _).le)
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le hL 3)
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    push_cast
    unfold u
    linarith only [hy]

end
end Paley.Raise

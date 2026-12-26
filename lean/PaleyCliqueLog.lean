import PaleyCliqueThreshold

/-! Explicit asymptotic consequences of the integer power bounds. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

variable {A : Finset (ZMod p)}

theorem log_two_upper : Real.log 2 ≤ 7/8 := by
  have hh : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hl := Real.log_pow (Real.sqrt 2) 2
  rw [hh] at hl
  norm_num at hl
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt 2)
  have hu : Real.sqrt 2 ≤ 23/16 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith only [hl,h,hu]

theorem log_scale {x b : ℝ} (hx : 0 ≤ x) (hb : b ≤ x^2)
    (h : ∀ d : ℕ, 1 ≤ d → (3*(d:ℝ)-1)*b ≤
      (3*(d:ℝ)-1)*(41*d*Real.log 2) + d*x^2) :
    b ≤ x^2/3 + 8*x := by
  by_cases hs : x ≤ 12
  · nlinarith
  let d := ⌈x/16⌉₊
  have h1 : x/16 ≤ (d : ℝ) := Nat.le_ceil _
  have h2 : (d : ℝ) < x/16+1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : 1 ≤ d := by
    by_contra! hh
    rw [show d = 0 by omega,Nat.cast_zero] at h1
    linarith
  have h4 : (1:ℝ) ≤ d := by exact_mod_cast h3
  have h5 : 41*(d:ℝ)*Real.log 2 ≤ (16/3)*x := by
    linarith only [mul_le_mul_of_nonneg_left log_two_upper (Nat.cast_nonneg d),h2,hs]
  have ha : 0 < 3*(d:ℝ)-1 := by linarith
  apply le_of_mul_le_mul_left _ ha
  have h6 := mul_le_mul_of_nonneg_left h5 ha.le
  have h7 : x ≤ 8*(3*(d:ℝ)-1) := by linarith only [h1,h4]
  linarith only [h d h3,h6,mul_le_mul_of_nonneg_right h7 hx]


theorem clique_log (hp : p ≠ 2) (ha : 0 < A.card)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    Real.log A.card ≤ Real.log p / 3 + 8*Real.sqrt (Real.log p) := by
  have h1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hx := Real.sq_sqrt (Real.log_nonneg h1.le)
  have hap : A.card ≤ p := by simpa [ZMod.card] using A.card_le_univ
  have hb : Real.log A.card ≤ Real.log p :=
    Real.log_le_log (by positivity) (by exact_mod_cast hap)
  apply (log_scale (Real.sqrt_nonneg (Real.log p)) (hb.trans_eq hx.symm) ?_).trans_eq
  · rw [hx]
  intro d hd
  have hh : (A.card:ℝ)^(3*d-1) ≤ ((2:ℝ)^(41*d))^(3*d-1)*(p:ℝ)^d := by
    exact_mod_cast clique_explicit hp hd hc
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_pow,Real.log_pow,Nat.cast_sub (show 1 ≤ 3*d by omega)] at hl
  push_cast at hl
  rw [hx]
  exact hl

theorem clique_sqrt_log (hp : p ≠ 2)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    (A.card : ℝ) ≤ (p : ℝ) ^ (1/3 : ℝ) * Real.exp (8*Real.sqrt (Real.log p)) := by
  have h1 : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Real.rpow_def_of_pos h1,← Real.exp_add]
  by_cases ha : 0 < A.card
  · apply (Real.log_le_iff_le_exp (by positivity : 0 < (A.card : ℝ))).mp
    linarith only [clique_log hp ha hc]
  rw [show A.card = 0 by omega,Nat.cast_zero]
  exact (Real.exp_pos _).le


theorem clique_epsilon {ε : ℝ} (he : 0 < ε)
    (hp : p ≠ 2) (hl : Real.exp ((8/ε)^2) ≤ (p : ℝ))
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → quadraticChar (ZMod p) (a-b) = 1) :
    (A.card : ℝ) ≤ (p : ℝ) ^ (1/3 + ε : ℝ) := by
  have h1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at ht
  have hs := Real.sq_sqrt (Real.log_nonneg h1.le)
  have hx := Real.sqrt_nonneg (Real.log p)
  have hb : 8/ε ≤ Real.sqrt (Real.log p) := by nlinarith only [ht,hs,hx]
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hb) hx
  refine (clique_sqrt_log hp hc).trans ?_
  rw [Real.rpow_def_of_pos (by linarith : 0 < (p:ℝ)),
      Real.rpow_def_of_pos (by linarith : 0 < (p:ℝ)),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [h,congrArg (fun x : ℝ => x*ε) hs]

end
end Paley.Raise

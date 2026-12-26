import PaleyColumns
import Mathlib.Analysis.Real.Sqrt

/-! Explicit bounds for every support. We take J = floor(2.002 sqrt p)
in the large-support case and bound small supports directly. -/
namespace Paley.Frame
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem column_budget (hp : p ≠ 2) (Ω : Finset (Index p)) (k : Index p)
    {J : ℕ} (hm : 8 ≤ Ω.eraseNone.card) (hb : Ω.eraseNone.card ≤ J)
    (ht : 100*J ≤ (p-1)/2) (hj : 4*((p-1)/2) ≤ Ω.eraseNone.card*J) :
    let n : ℤ := Ω.card
    let m : ℤ := Ω.eraseNone.card
    (m-8)*(m-1)^2 ≤ 2000*(J : ℤ)*(n^2+2*n+m+8*J-mass Ω k) := by
  let A := Ω.eraseNone
  let U := part A k 1
  let V := part A k (-1)
  have hu := equation18_wide hp A U hm (filter_subset _ _) hb ht hj
  have hv := equation18_wide hp A V hm (filter_subset _ _) hb ht hj
  have h := mass_split Ω k
  have hmn : (A.card : ℤ) ≤ U.card + (V.card : ℤ) + 1 := by
    exact_mod_cast (part_sizes A k).1
  have hm' : (8 : ℤ) ≤ A.card := by exact_mod_cast hm
  have hsq : ((A.card : ℤ)-1)^2 ≤ 2*((U.card : ℤ)^2+(V.card : ℤ)^2) := by
    have h1 := pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ A.card-1)
      (by omega : (A.card : ℤ)-1 ≤ U.card + (V.card : ℤ)) 2
    linarith only [h1,sq_nonneg ((U.card : ℤ)-V.card)]
  change mass Ω k + diffGap A U + diffGap A V ≤ _ at h
  dsimp only
  unfold U V A at *
  linarith only [hu,hv,mul_le_mul_of_nonneg_left h (Int.natCast_nonneg J),
    mul_le_mul_of_nonneg_left hsq (by omega : (0 : ℤ) ≤ Ω.eraseNone.card-8)]

theorem frame_arithmetic {x n m j y : ℝ} (hx : 10^7 ≤ x)
    (hn : n ≤ (1+1/20000)*x) (hm : 9999/10000*x ≤ m) (hmn : m ≤ n)
    (hj : 0 < j) (hju : j ≤ 2002/1000*x)
    (h : (m-8)*(m-1)^2 ≤ 2000*j*(n^2+2*n+m+8*j-y)) :
    y ≤ (99993/100000)^2*x^2 := by
  have hx' : 0 < x := by linarith
  have h1 : 999/1000*x ≤ m-8 := by linarith
  have h2 : (999/1000*x)^2 ≤ (m-1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by linarith)
  have hs : 248/1000000*x^2 ≤ n^2+2*n+m+8*j-y := by
    apply le_of_mul_le_mul_left _ (show 0 < 2000*j by positivity)
    have h4 := mul_le_mul_of_nonneg_right hju (sq_nonneg x)
    linarith only [h,h3,h4,show 0 ≤ x^3 by positivity]
  have h5 := pow_le_pow_left₀ (by linarith : 0 ≤ n) hn 2
  linarith only [h5,hs,mul_le_mul_of_nonneg_right hx hx'.le,hn,hmn,hju,hx']

theorem frame_parameters {p m : ℕ} {x : ℝ} (hx : 10^7 ≤ x) (hp : x^2 = p)
    (hl : 9999/10000*x ≤ m) (hu : (m : ℝ) ≤ (1+1/20000)*x) :
    let J := ⌊2002/1000*x⌋₊
    8 ≤ m ∧ m ≤ J ∧ 100*J ≤ (p-1)/2 ∧ 4*((p-1)/2) ≤ m*J := by
  let J := ⌊2002/1000*x⌋₊
  have hx' : 0 < x := by linarith
  have hj : (J : ℝ) ≤ 2002/1000*x := Nat.floor_le (by positivity)
  have hj' : 2001/1000*x ≤ J := by
    have h : 2002/1000*x < (J : ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h1 : (8 : ℝ) ≤ m := by linarith
  have h2 : (m : ℝ) ≤ J := by linarith
  have h3 : 200*(J : ℝ)+1 ≤ p := by
    linarith only [hp,hj,mul_le_mul_of_nonneg_right hx hx'.le,hx]
  have h4 : 2*(p : ℝ) ≤ (m : ℝ)*J := by
    linarith only [hp,mul_le_mul hl hj' (by positivity) (by positivity),sq_nonneg x]
  have h3' : 200*J+1 ≤ p := by exact_mod_cast h3
  have h4' : 2*p ≤ m*J := by exact_mod_cast h4
  change 8 ≤ m ∧ m ≤ J ∧ 100*J ≤ (p-1)/2 ∧ 4*((p-1)/2) ≤ m*J
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by omega,by omega⟩

theorem mass_estimate (hp : 10^14 ≤ p) (Ω : Finset (Index p))
    (hΩ : Ω.card ≤ ⌊(1+1/20000)*Real.sqrt p⌋₊) (k : Index p) :
    (mass Ω k : ℝ) ≤ (99993/100000)^2*(p : ℝ) := by
  let x := Real.sqrt p
  have hx : 10^7 ≤ x := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have h : (10 : ℝ)^14 ≤ p := by exact_mod_cast hp
    linarith
  have he : x^2 = p := Real.sq_sqrt (by positivity)
  have hn : (Ω.card : ℝ) ≤ (1+1/20000)*x :=
    (Nat.cast_le.mpr hΩ).trans (Nat.floor_le (by positivity))
  rw [← he]
  by_cases hs : (Ω.card : ℝ) ≤ 99993/100000*x
  · have h : (mass Ω k : ℝ) ≤ (Ω.card : ℝ)^2 := by exact_mod_cast mass_bound Ω k
    rw [← mul_pow]
    exact h.trans (pow_le_pow_left₀ (by positivity) hs 2)
  have hm : (Ω.eraseNone.card : ℝ) ≤ Ω.card := by exact_mod_cast (finite_size Ω).1
  have ha : (Ω.card : ℝ) ≤ Ω.eraseNone.card + (1 : ℝ) := by
    exact_mod_cast (finite_size Ω).2
  have hl : 9999/10000*x ≤ Ω.eraseNone.card := by linarith
  obtain ⟨h1,h2,h3,h4⟩ := frame_parameters hx he hl (hm.trans hn)
  have h := column_budget (by omega : p ≠ 2) Ω k h1 h2 h3 h4
  let J := ⌊2002/1000*x⌋₊
  apply frame_arithmetic hx hn hl hm (j := J) (by exact_mod_cast
    (show 0 < J from (show 0 < Ω.eraseNone.card by omega).trans_le h2))
    (Nat.floor_le (by unfold x; positivity))
  dsimp only at h
  exact_mod_cast h
end Paley.Frame

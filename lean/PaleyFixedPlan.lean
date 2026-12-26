import PaleyFixedCharge

/-! A closed sufficient condition for all cutoffs and every dimension. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}

theorem fixed_plan (hk : 1 ≤ k) (he : 1 ≤ E) (hd : 0 < D) (hq : 2 ≤ q)
    (hK : 256*k^2*D*32768^(k-1) ≤ K)
    (hn : 128*K*E*q ≤ n) (hu : n ≤ 256*K*E*q)
    (hr : 0 < R) (ht : R ≤ n*q^(k-1))
    (hs : R < s) (hp : s+R < p) (hw : K*R+2*E < p) :
    Plan p n s E k R ((R : ℝ) * (E : ℝ)^(k-1) / D) := by
  induction k using Nat.strong_induction_on generalizing R D with
  | h k ih =>
    by_cases h : R ≤ n
    · exact .base (by positivity) h
    have hk' : 2 ≤ k := by
      by_contra! hx
      rw [show k-1 = 0 by omega,pow_zero,mul_one] at ht
      exact h ht
    have ha : 256*k^2*D ≤ K :=
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < 32768^(k-1))).trans hK
    have hb : k ≤ K := by
      have := (Nat.le_mul_of_pos_right _ hd).trans ha
      nlinarith
    have hqn : q ≤ n := (Nat.le_mul_of_pos_left _ (by
      have : 0 < K := by omega
      positivity : 0 < 128*K*E)).trans hn
    obtain ⟨M,hm,hm',hmr,hmn⟩ := fixed_cutoff hq hqn (by omega : n < R) ht hk'
    have w := fixed_window hk' he hb hn hq (by omega : n < R) hs hp hw hm hmr
    have hl := w.block
    have hb' := fixed_blocks hq hm hm' hl (by omega)
    refine .descend w (β := (E : ℝ)^(k-2)/(32768*D)) (by positivity)
      (fixed_saving hk' he hq hd ha hu hb' (by omega) hr) ?_
    intro j hj hj'
    have hK' : 256*(k-1)^2*(32768*D)*32768^(k-1-1) ≤ K := by
      apply le_trans _ hK
      rw [show k-1-1 = k-2 by omega,show (32768:ℕ)^(k-1) = 32768*32768^(k-2) by
        rw [← pow_succ',show k-2+1 = k-1 by omega]]
      have hh := Nat.mul_le_mul_right (256*D*32768*32768^(k-2))
        (Nat.pow_le_pow_left (Nat.sub_le k 1) 2)
      linarith only [hh]
    have hmul := Nat.mul_le_mul_left K (hj'.trans hmr.le)
    have hx := ih (k-1) (by omega) (R := j) (D := 32768*D) (by omega)
      (by positivity) hK' (by omega) (by rw [show k-1-1 = k-2 by omega]; exact hj'.trans hmn)
      (by omega) (by omega) (by omega)
    rw [show k-1-1 = k-2 by omega] at hx
    push_cast at hx
    convert hx using 1
    ring

end
end Paley.Raise

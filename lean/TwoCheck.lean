import PaleyPower

open Real Finset
open scoped Classical
namespace Paley.Raise
noncomputable section
variable {m n t p k d : ℕ} {r c ε η : ℝ}

set_option maxHeartbeats 800000 in
theorem printed_two (hd : 2 ≤ d) (he : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∃ T : ℕ, ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p))
    (G : Subgroup (ZMod p)ˣ) (u : ZMod p → (ZMod p)ˣ),
    let m : ℝ := A.card
    let n : ℝ := B.card
    let t : ℝ := Nat.card G
    G ≠ ⊤ → T ≤ Nat.card G → m*n ≤ t → t^(1+η) ≤ m*n^d →
    t^((d:ℝ)+η) ≤ m^(2*d-1)*n^d →
    K*(m*n)*(m*n/t)^(1/((d:ℝ)-1)) ≤
      ((∑ a ∈ A, (B.filter fun b => a+b ≠ 0 ∧
        ¬ ∃ h : G, a+b = ↑(u a*h.val)).card : ℕ) : ℝ) := by
  let C := (12*log 4)^(1/3:ℝ)+1
  have hc : (12*log 4)^(1/3:ℝ) < C := by unfold C; linarith
  have cp : 0 < C := (above_critical (by norm_num : (0:ℝ) < 1)
    (show critical 1 < C by simpa only [critical,mul_one] using hc)).1
  have dp : 1 < (d:ℝ) := by exact_mod_cast (by omega : 1 < d)
  let a := η/d
  let b := 1/((d:ℝ)-1)
  have ap : 0 < a := by unfold a; positivity
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨X₀,hX⟩ := theorem_six_defect hc
  obtain ⟨X₁,h1,hY⟩ := small_cube cp (lt_min ap bp)
  let Z := max X₀ X₁
  let r := exp (-Z)
  have rp : 0 < r := exp_pos _
  have ru : r ≤ 1 := exp_le_one_iff.mpr (by unfold Z; linarith [le_max_right X₀ X₁])
  obtain ⟨M,hM⟩ := dense_defect rp ru
  obtain ⟨L,hL⟩ := exists_nat_gt (exp (log ((M:ℝ)+1)/a))
  refine ⟨r/9000,by positivity,max L M,?_⟩
  intro p hp A B G u m n t hg ht hz ha hb
  change r/9000*(m*n)*(m*n/t)^b ≤ (defect A B G u:ℝ)
  have tp : 0 < t := by unfold t; exact_mod_cast (Nat.card_pos : 0 < Nat.card G)
  have hmn := lt_of_lt_of_le (by positivity : 0 < t^(1+η)) ha
  have hm : 0 < A.card := Nat.pos_of_ne_zero (by
    intro h; unfold m at hmn; simp [h] at hmn)
  have hn : 0 < B.card := Nat.pos_of_ne_zero (by
    intro h; unfold n at hmn; simp [h,show d ≠ 0 by omega] at hmn)
  have mp : 1 ≤ m := by unfold m; exact_mod_cast hm
  have np : 1 ≤ n := by unfold n; exact_mod_cast hn
  have mp' : 0 < m := by linarith
  have np' : 0 < n := by linarith
  obtain ⟨hN,hS,hA⟩ := size_logs hd mp' np' mp np hz ha hb
  let X := log (t/(m*n))
  by_cases h : Z ≤ X
  · have hu := hY X ((le_max_right _ _).trans h)
    have xp : 0 < X := h1.trans_le ((le_max_right _ _).trans h)
    have hxt : X ≤ log t := log_le_log (by positivity)
      (div_le_self tp.le (one_le_mul_of_one_le_of_one_le mp np))
    have hs := hu.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) xp.le).trans
      (mul_le_mul_of_nonneg_left hxt ap.le))
    have hD := hX p A B G u hm hn (proper_size G hg).le ((le_max_left _ _).trans h)
      (le_min (hs.trans hN) (hs.trans hS))
    have hr : (m*n/t)^b ≤ exp (-(C*X^(1/3:ℝ))) := by
      rw [rpow_def_of_pos (by positivity),exp_le_exp,
        show log (m*n/t) = -X by unfold X; rw [log_div (by positivity) tp.ne',
          log_div tp.ne' (by positivity)]; ring]
      linarith only [hu,mul_le_mul_of_nonneg_right (min_le_right a b) xp.le]
    refine le_trans ?_ hD
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) (by linarith)) hr
      (by positivity) (by positivity)
  · have hlog : log ((M:ℝ)+1) ≤ a*log t := by
      rw [mul_comm,← div_le_iff₀ ap,le_log_iff_exp_le tp]
      exact hL.le.trans (Nat.cast_le.mpr (le_of_max_le_left ht))
    have hma : M ≤ A.card := by
      have h' := (log_le_log_iff (by positivity) mp').mp (hlog.trans hA)
      exact Nat.cast_le.mp (show (M:ℝ) ≤ m by linarith)
    have hnb : M ≤ B.card := by
      have h' := (log_le_log_iff (by positivity) np').mp (hlog.trans hN)
      exact Nat.cast_le.mp (show (M:ℝ) ≤ n by linarith)
    have hw : r*t ≤ m*n := by
      rw [show r = (exp Z)⁻¹ from exp_neg _,inv_mul_le_iff₀ (by positivity),
        ← div_le_iff₀ (by positivity),← log_le_iff_le_exp (by positivity)]
      exact (lt_of_not_ge h).le
    have hD := hM p A B G u hg hma hnb (le_of_max_le_right ht) hw
    have hr := rpow_le_one (by positivity : 0 ≤ m*n/t) ((div_le_one tp).mpr hz) bp.le
    apply le_trans (mul_le_of_le_one_right (by positivity) hr)
    unfold m n
    linarith only [hD]
end
end Paley.Raise

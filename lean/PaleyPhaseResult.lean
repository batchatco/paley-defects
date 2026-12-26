import PaleyPhaseSize

/-! An explicit relative gap, uniform in the character and the sets. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]
variable {χ : MulChar (ZMod p) ℂ}

variable {z : ℝ}

theorem character_rate (hk : 1 ≤ k) (hχ : χ^k = 1) (hne : χ ≠ 1)
    (A B : Finset (ZMod p))
    (hz : 4*(k:ℝ)^2*Real.exp (399/50*logRoot p+294/5) ≤ Real.exp z)
    (ha : (p:ℝ)^(1/3:ℝ)*Real.exp z ≤ A.card)
    (hb : (p:ℝ)^(1/3:ℝ)*Real.exp z ≤ B.card) :
    (A.card:ℝ)*B.card*Real.exp (-z) ≤ characterGap χ A B := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨H,hH,hu,hc⟩ := choose_height hp
  have hh : 8*(k:ℝ)^2*penalty H ≤ Real.exp z := by
    linarith only [hz,mul_le_mul_of_nonneg_left hc (sq_nonneg (k:ℝ))]
  have h0 : 2*((k:ℝ)^2*penalty H) ≤ Real.exp z := by
    linarith only [hh,show (0:ℝ) ≤ (k:ℝ)^2*penalty H by positivity]
  obtain ⟨y,hy,hp',hmin,hl⟩ := select_cube hp
  have hm := phase_trim hl h0 ha
  have hn := phase_trim hl h0 hb
  have hk' : penalty H ≤ k^2*penalty H := Nat.le_mul_of_pos_left _ (by positivity)
  have hx : B.card ≤ p := by simpa [ZMod.card] using card_le_univ B
  obtain ⟨hw,hy',_⟩ := root_room hH hu hy hp' hmin hl
    ((Nat.mul_le_mul_right y hk').trans (hn.trans hx))
  obtain ⟨ht,ht'⟩ := phase_kernel hk hχ hne
  have hroom := phase_room hH hk hy hp' hl ht' (hn.trans hx)
  have hB : B.Nonempty := by
    apply card_pos.mp
    exact lt_of_lt_of_le (by unfold penalty; positivity) hn
  obtain ⟨c,hc'⟩ := phase_defect hk hχ A B hB
  obtain ⟨hf,hg,_⟩ := penalty_bounds hH
  have he := Nat.mul_le_mul_right y (hf.trans hk')
  have hd := cube_defect A B χ.toUnitHom.ker c hH hw hy' (he.trans hm) (he.trans hn)
    ht hroom (by omega)
  have hg' : (A.card:ℝ)*B.card ≤ (penalty H:ℝ)*defect A B χ.toUnitHom.ker c := by
    exact_mod_cast hd.trans (Nat.mul_le_mul_right _ hg)
  have hpos : 0 ≤ characterGap χ A B :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) hc') (by positivity)
  rw [Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos z)).mpr
  linarith only [hg',mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (penalty H)),
    mul_le_mul_of_nonneg_right hh hpos]

end
end Paley.Raise

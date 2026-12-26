import PaleySharpRatio

/-! Trim both sets at once, keeping the preferred cosets fixed. -/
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

variable [Fact p.Prime]

theorem trim_both (G : Subgroup (ZMod p)ˣ) (c : ZMod p → (ZMod p)ˣ)
    (hn : 0 < n) (h : ∀ A B : Finset (ZMod p), A.card = n → B.card = n →
      A.card*B.card ≤ K*defect A B G c)
    (A B : Finset (ZMod p)) (ha : n ≤ A.card) (hb : n ≤ B.card) :
    A.card*B.card ≤ K*defect A B G c := by
  rw [mul_comm]
  unfold defect
  rw [mul_sum]
  apply extend_sum _ hn _ A ha
  intro S hs
  rw [← mul_sum,mul_comm]
  exact extend_defect S G c hn (h S · hs) B hb

theorem trim_defect (hu : 0 < U) (hc : 0 < C) (ht : 12*log 4*U < C^3) :
    ∀ᶠ Y : ℝ in atTop, ∀ (p n : ℕ) [Fact p.Prime] (A B : Finset (ZMod p))
      (G : Subgroup (ZMod p)ˣ) (c : ZMod p → (ZMod p)ˣ),
      n ≤ A.card → n ≤ B.card → 0 < n → n^2 ≤ Nat.card G → 2*Nat.card G ≤ p →
      (Nat.card G:ℝ) ≤ (n:ℝ)^2*exp (U*Y^3) →
      exp (C*Y) ≤ n → exp (C*Y)*Nat.card G ≤ (n:ℝ)^3 →
      (A.card:ℝ)*B.card*exp (-(C*Y)) ≤ (defect A B G c:ℝ) := by
  filter_upwards [uniform_profile hu hc ht] with Y h
  obtain ⟨δ,τ,a,g,I,i,r,hI,hi,he,hf⟩ := h
  intro p n hp A B G c ha hb hn hl hk hx hw hz
  have hd : A.card*B.card ≤ sharpExpense i (level τ i)*defect A B G c := by
    apply trim_both G c hn _ A B ha hb
    intro S T hs ht'
    apply sharp_defect r hI hi
    · rwa [hs]
    · rw [ht']; exact_mod_cast he.trans hw
    · rwa [hs,ht',← sq]
    · rw [hs,ht']
      linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 27*((i:ℝ)+1) by positivity),
        mul_le_mul_of_nonneg_left hf (sq_nonneg (n:ℝ))]
    · exact hk
    · rw [hs,ht',← pow_succ]
      exact_mod_cast (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (Nat.card G))).trans hz
  rw [exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos _)).mpr
  rw [mul_comm (↑(defect A B G c) : ℝ)]
  exact le_trans (by exact_mod_cast hd :
      (A.card:ℝ)*B.card ≤ (sharpExpense i (level τ i):ℝ)*defect A B G c)
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

end
end Paley.Raise

import PaleySharpWindow

/-! A descent loss tending to four as δ tends to zero. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}

def stepLoss (δ : ℝ) := 4*(1+50*δ)

theorem loss_margin (hd : 0 < δ) (hs : δ ≤ 1/100) :
    (1+δ)*(1+12*δ)^2 ≤ (1-10*δ)*(1+50*δ) := by
  have h := mul_le_mul_of_nonneg_left hs (sq_nonneg δ)
  nlinarith only [h,mul_le_mul_of_nonneg_left hs hd.le,hd]

theorem sharp_triangular {B m r f p' e x : ℝ}
    (hd : 0 < δ) (hs : δ ≤ 1/100)
    (hf : 2*w ≤ f) (hm : m+1 ≤ 4*(1+12*δ)*w)
    (hb : B*f ≤ (1+δ)*r)
    (hw : 0 < w) (hB : 0 ≤ B) (hm' : 0 ≤ m) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hθ : 0 ≤ θ)
    (hwe : n*w = e*p') :
    B*(n*(θ/stepLoss δ*x*(m*(m+1)/2))) ≤ (1-10*δ)*θ*r*p'*e*x := by
  have h1 := (mul_le_mul_of_nonneg_left hf hB).trans hb
  have h2 := mul_le_mul (show m ≤ 4*(1+12*δ)*w by linarith) hm (by positivity)
    (by positivity)
  have hh : B*(m*(m+1)) ≤ 8*(1-10*δ)*(1+50*δ)*r*w := by
    apply le_of_mul_le_mul_right _ hw
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith only [h3,mul_le_mul_of_nonneg_right (loss_margin hd hs)
      (show 0 ≤ r*w^2 by positivity)]
  unfold stepLoss
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ n*θ*x by positivity),
    congrArg (fun y : ℝ => (1-10*δ)*(1+50*δ)*r*θ*x*y) hwe]


theorem block_square {B m r f p' e : ℝ}
    (hs : δ ≤ 1/100) (hf : 2*w ≤ f) (hm : m ≤ 5*w)
    (hb : B*f ≤ (1+δ)*r)
    (hw : 0 < w) (hB : 0 ≤ B) (hm' : 0 ≤ m) (hr : 0 ≤ r)
    (hwe : n*w = e*p') :
    B*m^2*n ≤ 32*r*e*p' := by
  have h1 : B*w ≤ r := by
    linarith only [hb,mul_le_mul_of_nonneg_left hf hB,mul_le_mul_of_nonneg_right hs hr,hr]
  have hh : B*m^2 ≤ 32*r*w := by
    apply le_of_mul_le_mul_right _ hw
    linarith only [mul_le_mul h1 (pow_le_pow_left₀ hm' hm 2) (sq_nonneg _) hr,
      mul_nonneg hr (sq_nonneg w)]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n),
    congrArg (fun y : ℝ => 32*r*y) hwe]

theorem tail_bound (h : SharpRoom n k E R K δ θ)
    (b : Rounding n k E R (K*R) L N A δ w) :
    (↑(2*E-2-A:ℕ):ℝ)^(k-1) ≤ δ*θ*(E:ℝ)^(k-1) := by
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) b.bounds.2.2.2.2 (k-1)
  rw [mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right h.tail (by positivity))

end
end Paley.Raise

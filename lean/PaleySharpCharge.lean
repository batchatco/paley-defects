import PaleySharpCost

/-! The complete charge, including the first-slice remainder. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}

set_option maxHeartbeats 700000 in
theorem charge_real {b m r f p' e x y l u' : ℝ}
    (hd : 0 < δ) (hs : δ ≤ 1/100) (ht : 0 < θ)
    (hb : 0 ≤ b) (hr : 0 < r) (hf : 0 ≤ f)
    (hp : 0 < p') (he : 0 < e) (hx : 0 < x)
    (hB : b*f ≤ (1+δ)*r) (hu : u'^2*r ≤ δ*θ*p')
    (hc : 64*l^2 ≤ δ*θ*n) (hy : y ≤ δ*θ*(e*x))
    (h2 : b*m^2*n ≤ 32*r*e*p')
    (h3 : b*(n*(θ/stepLoss δ*x*(m*(m+1)/2))) ≤ (1-10*δ)*θ*r*p'*e*x) :
    u'*r*(u'*r*(e*x)) + b*(l*m*(l*m*x) +
      n*(θ/stepLoss δ*x*(m*(m+1)/2)) + f*(p'+1)*y) <
    (p'+1)*(θ*r*(e*x)) := by
  have h1 := mul_le_mul_of_nonneg_right hu (show 0 ≤ r*e*x by positivity)
  have h4 := mul_le_mul_of_nonneg_right hc (show 0 ≤ b*m^2*x by positivity)
  have h5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ δ*θ*x by positivity)
  have h6 : b*f ≤ 2*r := by linarith only [hB,mul_le_mul_of_nonneg_right hs hr.le,hr]
  have h7 := mul_le_mul_of_nonneg_right hy (show 0 ≤ b*f*(p'+1) by positivity)
  have h8 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ (p'+1)*δ*θ*e*x by positivity)
  have h9 := mul_le_mul_of_nonneg_right hs (show 0 ≤ θ*r*e*x by positivity)
  have h10 : 0 < δ*θ*r*p'*e*x := by positivity
  linarith only [h1,h3,h4,h5,h7,h8,h9,h10,show 0 < θ*r*e*x by positivity]


set_option maxHeartbeats 600000 in
theorem sharp_charge (h : SharpRoom n k E R K δ θ)
    (b : Rounding n k E R (K*R) L N A δ w) :
    chargeAt n k E R (K*R) L (4*N) A (θ/stepLoss δ*(E:ℝ)^(k-2)) <
      (↑(K*R+1:ℕ):ℝ)*(θ*R*(E:ℝ)^(k-1)) := by
  have hk := h.dim
  have hr := h.large
  have hR : 0 < R := by omega
  have he := h.pos
  obtain ⟨hK,hKn,_,_⟩ := h.basic
  obtain ⟨_,_,hm,hb,_⟩ := b.bounds
  have hθ := h.frac
  have hd := h.eps
  have hx : (E:ℝ)^(k-1) = E*(E:ℝ)^(k-2) := by
    rw [← pow_succ',show k-2+1 = k-1 by omega]
  have hh := tail_bound h b
  rw [hx] at hh
  have h1 : (k:ℝ)^2*R ≤ δ*θ*↑(K*R:ℕ) := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right h.cost (Nat.cast_nonneg R),
      mul_nonneg (sq_nonneg (k:ℝ)) (Nat.cast_nonneg R)]
  have h2 : 64*(↑(k-1:ℕ):ℝ)^2 ≤ δ*θ*n := by
    refine le_trans ?_ (h.cost.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hKn)
      (by positivity)))
    gcongr
    omega
  have h3 := block_square h.small b.width hm hb b.wpos (by positivity) (by positivity)
    (by positivity) b.mass
  have h4 := sharp_triangular hd h.small b.width b.cutUp hb b.wpos
    (by positivity) (by positivity) (by positivity)
    (show 0 ≤ (E:ℝ)^(k-2) by positivity) hθ.le b.mass
  have ht := charge_real hd h.small hθ (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) hb h1 h2 hh h3 h4
  unfold chargeAt cap
  rw [show k-1-1 = k-2 by omega]
  push_cast at ht ⊢
  rw [hx]
  exact ht

end
end Paley.Raise

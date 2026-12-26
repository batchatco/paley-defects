import PaleyAdaptiveAsymptotic

/-! Rounded choices for the near-optimal block width and early layers. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}

structure SharpRoom (n k E R K : ℕ) (δ θ : ℝ) : Prop where
  dim : 2 ≤ k
  pos : 0 < E
  large : n < R
  eps : 0 < δ
  small : δ ≤ 1/100
  frac : 0 < θ
  one : θ ≤ 1
  size : 1 ≤ δ*E
  cost : 64*(k:ℝ)^2 ≤ δ*θ*K
  shrink : 128*(K:ℝ)*E ≤ δ*n
  tail : (1-δ)^(k-1) ≤ δ*θ

structure Rounding (n k E R P L N A : ℕ) (δ w : ℝ) : Prop where
  eps : 0 < δ
  small : δ ≤ 1/100
  pos : 0 < E
  npos : 0 < n
  wpos : 0 < w
  mass : n*w = E*(P:ℝ)
  width : 2*w ≤ L
  widthUp : (L:ℝ) ≤ 2*(1+δ)*w
  cut : (1+10*δ)*w ≤ N
  cutUp : (4:ℝ)*N + 1 ≤ 4*(1+12*δ)*w
  early : (1+δ)*E ≤ (A:ℝ)+1
  upper : (A:ℝ)+1 ≤ (1+2*δ)*E
  gap : 2*(E:ℝ)*k ≤ δ*w
  thin : 2*(E:ℝ) ≤ δ*n
  narrow : 128*w ≤ δ*R
  deg : 2*(E:ℝ) ≤ δ*P

theorem SharpRoom.basic (h : SharpRoom n k E R K δ θ) :
    1 ≤ K ∧ K ≤ n ∧ 64*(k:ℝ)^2 ≤ δ*K ∧ 2*(E:ℝ) ≤ δ*n := by
  have hd := h.eps
  have h1 := h.cost.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hd.le h.one) (Nat.cast_nonneg _))
  have hk : (2:ℝ) ≤ k := by exact_mod_cast h.dim
  have ht : (1:ℝ) ≤ K := by
    have := mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg K)
    nlinarith
  have he : (1:ℝ) ≤ E := by exact_mod_cast h.pos
  have hu : (K:ℝ) ≤ n := by
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg K),
      mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg n),h.shrink,Nat.cast_nonneg (α := ℝ) n]
  refine ⟨by exact_mod_cast ht,by exact_mod_cast hu,h1,?_⟩
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg E),h.shrink,
    Nat.cast_nonneg (α := ℝ) E]


theorem SharpRoom.round (h : SharpRoom n k E R K δ θ) :
    ∃ L N A w, Rounding n k E R (K*R) L N A δ w := by
  obtain ⟨hK,hn,ht,hh⟩ := h.basic
  have hd := h.eps
  have he := h.pos
  have hk : (2:ℝ) ≤ k := by exact_mod_cast h.dim
  have hkn : 0 < n := by omega
  have hr := h.large
  have hn' : (0:ℝ) < n := by positivity
  have hr' : (n:ℝ) ≤ R := by exact_mod_cast hr.le
  let w := (E:ℝ)*(↑(K*R : ℕ) : ℝ)/n
  have hw : (n:ℝ)*w = (E:ℝ)*↑(K*R : ℕ) := mul_div_cancel₀ _ hn'.ne'
  have hw' := hw
  rw [Nat.cast_mul] at hw'
  have hr0 : 0 < R := by omega
  have hp : 0 < w := by unfold w; rw [Nat.cast_mul]; positivity
  have hle : 2*(k:ℝ) ≤ δ*K := by nlinarith
  have hg : 2*(E:ℝ)*k ≤ δ*w := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul hr' hle (by positivity) (by positivity)) (Nat.cast_nonneg E),
      congrArg (fun x : ℝ => δ*x) hw']
  have hw1 : 1 ≤ δ*w := by
    nlinarith only [hg,hk,show (1:ℝ) ≤ E by exact_mod_cast he]
  refine ⟨⌈2*w⌉₊,⌈(1+10*δ)*w⌉₊,⌊(1+δ)*(E:ℝ)⌋₊,w,hd,h.small,he,hkn,hp,
    hw,Nat.le_ceil _,?_,Nat.le_ceil _,?_,(Nat.lt_floor_add_one _).le,?_,hg,hh,?_,?_⟩
  · linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2*w by positivity),hw1]
  · linarith only [Nat.ceil_lt_add_one (show 0 ≤ (1+10*δ)*w by positivity),hw1]
  · linarith only [Nat.floor_le (show 0 ≤ (1+δ)*(E:ℝ) by positivity),h.size]
  · apply le_of_mul_le_mul_left _ hn'
    linarith only [hw',mul_le_mul_of_nonneg_right h.shrink (Nat.cast_nonneg R)]
  · rw [Nat.cast_mul]
    have hh' : (E:ℝ) ≤ R := by
      linarith only [hh,mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg n),
        hr',Nat.cast_nonneg (α := ℝ) n]
    linarith only [hh',mul_le_mul_of_nonneg_right (show 2 ≤ δ*K by linarith)
      (Nat.cast_nonneg R)]

end
end Paley.Raise

import PaleySharpRound

/-! Verification of the Wronskian and interpolation constraints. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}

theorem Rounding.roots (h : Rounding n k E R P L N A δ w) (hk : 2 ≤ k) :
    (A+1)*(P+A) < (n-A)*(N-A) := by
  have hd := h.eps
  have he := h.pos
  have hn := h.npos
  have hw := h.wpos
  have hs := h.small
  have ha : (A:ℝ) ≤ 2*E := by
    linarith only [h.upper,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg E),
      Nat.cast_nonneg (α := ℝ) E]
  have hh : (A:ℝ) ≤ δ*w := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [ha,h.gap,mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg E),
      Nat.cast_nonneg (α := ℝ) E]
  have h1 : (A:ℝ)+1 ≤ (1+2*δ)*E := h.upper
  have h2 : (P:ℝ)+A ≤ (1+δ)*P := by linarith only [ha,h.deg]
  have h3 : (1-δ)*n ≤ (↑(n-A:ℕ):ℝ) := by
    have hx : (n:ℝ) ≤ (↑(n-A:ℕ):ℝ)+A := by exact_mod_cast (show n ≤ n-A+A by omega)
    linarith only [h.thin,ha,hx]
  have h4 : (1+9*δ)*w ≤ (↑(N-A:ℕ):ℝ) := by
    have hx : (N:ℝ) ≤ (↑(N-A:ℕ):ℝ)+A := by exact_mod_cast (show N ≤ N-A+A by omega)
    linarith only [h.cut,hh,hx]
  have hg : (1+2*δ)*(1+δ) < (1-δ)*(1+9*δ) := by nlinarith
  have hh' : ((A:ℝ)+1)*(P+A:ℝ) < (↑(n-A:ℕ):ℝ)*↑(N-A:ℕ) := by
    apply lt_of_le_of_lt (mul_le_mul h1 h2 (by positivity) (by positivity))
    apply lt_of_lt_of_le _ (mul_le_mul h3 h4 (by positivity) (by positivity))
    linarith only [mul_lt_mul_of_pos_right hg (show 0 < (n:ℝ)*w by positivity),
      congrArg (fun x : ℝ => (1+2*δ)*(1+δ)*x) h.mass]
  exact_mod_cast hh'


theorem Rounding.bounds (h : Rounding n k E R P L N A δ w) :
    0 < L ∧ (L:ℝ) ≤ δ*R ∧ (4:ℝ)*N ≤ 5*w ∧
    (↑((R+L-1)/L : ℕ):ℝ)*L ≤ (1+δ)*R ∧ (↑(2*E-2-A:ℕ):ℝ) ≤ (1-δ)*E := by
  have hw := h.wpos
  have hs := h.small
  have he := h.pos
  have hd := h.eps
  have hl : 0 < L := by exact_mod_cast (show (0:ℝ) < L by linarith [h.width])
  have hu : (L:ℝ) ≤ δ*R := by
    linarith only [h.widthUp,mul_le_mul_of_nonneg_right hs hw.le,h.narrow,hw]
  refine ⟨hl,hu,?_,?_,?_⟩
  · linarith only [h.cutUp,mul_le_mul_of_nonneg_right hs hw.le,hw]
  · have h0 : (↑((R+L-1)/L : ℕ):ℝ)*L ≤ (R:ℝ)+L := by
      exact_mod_cast (Nat.div_mul_le_self (R+L-1) L).trans (Nat.sub_le _ _)
    linarith only [h0,hu]
  · by_cases h0 : 2*E-2 ≤ A
    · rw [Nat.sub_eq_zero_of_le h0,Nat.cast_zero]
      exact mul_nonneg (by linarith) (by positivity)
    have h1 : (↑(2*E-2-A:ℕ):ℝ)+A+2 = 2*E := by
      exact_mod_cast (show 2*E-2-A+A+2 = 2*E by omega)
    linarith only [h1,h.early]

theorem sharp_window (h : SharpRoom n k E R K δ θ)
    (b : Rounding n k E R (K*R) L N A δ w)
    (hs : R < s) (hp : s+R < p) (hw : K*R+2*E < p) :
    Window p n s E k R (K*R) L N (4*N) A := by
  obtain ⟨hl,_,hM,_,_⟩ := b.bounds
  have h0 := h.pos
  have ht := h.small
  have he := h.size
  have hr := h.large
  have hk := h.dim
  have hn := b.npos
  have hw' := b.wpos
  have hu : (A:ℝ)+2 ≤ 2*E := by
    linarith only [b.upper,he,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg E)]
  have ha : A+2 ≤ 2*E := by exact_mod_cast hu
  have hh : (4:ℝ)*N < R := by
    linarith only [hM,b.narrow,hw',mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg R)]
  have h1 : 4*N < R := by exact_mod_cast hh
  have hg : (L:ℝ)+2*N+k*(2*(E:ℝ)) ≤ 4*N := by
    linarith only [b.widthUp,b.cut,b.gap,mul_pos h.eps hw']
  have hg' : L+2*N+k*(2*E) ≤ 4*N := by exact_mod_cast hg
  have hm := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le (2*E) 2)
  have h2 : (k:ℝ)*(2*E:ℝ) < n := by
    have ht' := h.shrink
    have h3 := h.basic.2.2.1
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have h4 : (k:ℝ) ≤ K := by
      nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg K)]
    linarith only [ht',mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg E),
      mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n),show (0:ℝ) < n by positivity]
  have h3 : k*(2*E) < n := by exact_mod_cast h2
  exact ⟨hk,h0,hs,hp,by omega,by omega,hl,by omega,by omega,h1,b.roots hk⟩

end
end Paley.Raise

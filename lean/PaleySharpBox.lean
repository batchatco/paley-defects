import PaleySharpProfile

/-! Integral enlargement sizes and their effect on the degree constraint. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}
open Real
variable {i I : ℕ}

theorem round_height (r : Rates δ τ a g) (hz : 0 < z)
    (hv : 2*τ ≤ z*(z-v)) (hs : z-v ≤ δ)
    (he : z+1 ≤ δ*E) (hn : E*exp z ≤ n) :
    ∃ h : ℕ, ∃ x : ℝ, 0 < h ∧ h ≤ E ∧ 0 < x ∧ x ≤ 1 ∧ (E:ℝ)*x = h ∧
      2*τ-δ ≤ x*z ∧ (↑(E+h:ℕ):ℝ)*exp v ≤ n := by
  have ht := r.positive.2.2.2
  have hd := r.eps
  have h0 : (0:ℝ) < E := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos hd.le hh]
  let h := ⌈(2*τ-δ)*E/z⌉₊
  have h1 : (2*τ-δ)*E/z ≤ h := Nat.le_ceil _
  have h2 : (h:ℝ) < (2*τ-δ)*E/z+1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by linarith) h0.le) hz.le)
  have h3 : (0:ℝ) < h := (div_pos (mul_pos (by linarith) h0) hz).trans_le h1
  let x := (h:ℝ)/E
  have hx : 0 < x := div_pos h3 h0
  have hx' : E*x = (h:ℝ) := mul_div_cancel₀ _ h0.ne'
  have hh : 2*τ-δ ≤ x*z := by
    apply le_of_mul_le_mul_left _ h0
    rw [← mul_assoc,hx',mul_comm (E:ℝ)]
    exact (div_le_iff₀ hz).mp h1
  have hu : x ≤ z-v := by
    apply le_of_mul_le_mul_left _ (mul_pos hz h0)
    have hm := (lt_div_iff₀ hz).mp (show (h:ℝ)-1 < (2*τ-δ)*E/z by linarith)
    linarith only [hm,he,mul_le_mul_of_nonneg_right hv h0.le,
      congrArg (fun w : ℝ => z*w) hx']
  have hu' : x ≤ 1 := by linarith [r.small]
  refine ⟨h,x,by exact_mod_cast h3,?_,hx,hu',hx',hh,?_⟩
  · have : (h:ℝ) ≤ E := hx' ▸ mul_le_of_le_one_right h0.le hu'
    exact_mod_cast this
  · have hle := (add_one_le_exp x).trans (exp_le_exp.mpr hu)
    rw [exp_sub] at hle
    have hb := (le_div_iff₀ (exp_pos v)).mp hle
    rw [Nat.cast_add,← hx']
    linarith only [mul_le_mul_of_nonneg_left hb h0.le,hn]


theorem box_width {x : ℝ} (b : SharpRoom n (i+2) E R K δ θ)
    (hj : n < j) (hh : h ≤ E) (hx : 0 < x) (hu : x ≤ 1) :
    ∃ r : ℕ, 0 < r ∧ (j:ℝ)*x ≤ r ∧
      (↑(j+r+i*h:ℕ):ℝ) ≤ (1+x+δ)*j ∧ j+r+i*h ≤ 4*j := by
  have h0 : 0 < j := by omega
  have hd := b.eps
  have hs := b.small
  have he := b.pos
  have ht := b.basic.2.2.1
  push_cast at ht
  have hk : (i:ℝ)+2 ≤ K := by
    nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg K)]
  have hK : i+2 ≤ K := by exact_mod_cast hk
  have hg : 1+i*h ≤ K*E := by
    have h1 := Nat.mul_le_mul hK (le_refl E)
    rw [add_mul] at h1
    have := Nat.mul_le_mul_left i hh
    omega
  have hg' : (1:ℝ)+i*h ≤ K*E := by exact_mod_cast hg
  have ht' : (1:ℝ)+i*h ≤ δ*j := by
    have h1 : (n:ℝ) ≤ j := by exact_mod_cast hj.le
    linarith only [hg',b.shrink,mul_le_mul_of_nonneg_left h1 hd.le,
      show (0:ℝ) ≤ K*E by positivity]
  let r := ⌈(j:ℝ)*x⌉₊
  have hr : (j:ℝ)*x ≤ r := Nat.le_ceil _
  have hp : (0:ℝ) < r := (mul_pos (by positivity) hx).trans_le hr
  have h1 : (↑(j+r+i*h:ℕ):ℝ) ≤ (1+x+δ)*j := by
    push_cast
    unfold r
    linarith only [ht',Nat.ceil_lt_add_one (show (0:ℝ) ≤ j*x by positivity)]
  have h2 : (↑(j+r+i*h:ℕ):ℝ) ≤ 4*j := h1.trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  exact ⟨r,by exact_mod_cast hp,hr,h1,by exact_mod_cast h2⟩

end
end Paley.Raise

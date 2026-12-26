import PaleySharpEventual

/-! Initialization of the sharp descent using the same integral width
and pole choices as in the unequal-set estimate. -/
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

def labelFactor (i : ℕ) (z : ℝ) := ⌈2*((i:ℝ)+1)*exp z⌉₊
def sharpExpense (i : ℕ) (z : ℝ) := 128*(i+1)^3*labelFactor i z

theorem start_factors (r : Rates δ τ a g) (b : Ready δ τ a g (level τ i) i) :
    256*(i+1)^2 ≤ scaleK a (level τ i) ∧
    2048*scaleK a (level τ i) ≤ labelFactor i (level τ i) ∧
    level τ i + 1 ≤ δ*↑(2*(i+1):ℕ) := by
  let z := level τ i
  have hz : 0 < z := b.pos
  have hd := r.eps
  have hs := r.small
  have ht := r.positive.1
  obtain ⟨_,hl,hu⟩ := scaleK_bounds r.positive.2.1 hz.le
  have hn : 256 ≤ δ*exp ((1-a)*z) := b.narrow
  have hm : 4*τ ≤ δ*z := b.move
  have hi : z ≤ δ*i := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*τ by positivity)
    linarith only [congrArg (fun u : ℝ => δ*u) (level_sq ht i : z^2 = _),
      mul_le_mul_of_nonneg_right hm hz.le]
  have h1 : 1 ≤ z := by
    linarith only [hm,r.tau_one,mul_le_mul_of_nonneg_right hs hz.le,hz]
  refine ⟨?_,?_,?_⟩
  · have hh : exp ((a-1/2)*z) ≤ (scaleK a z:ℝ) :=
      (exp_le_exp.mpr (by linarith)).trans hl
    have hh' : 64*((i:ℝ)+1)^2 ≤ δ*exp ((a-1/2)*z) := b.dim
    have h2 : (256:ℝ)*((i:ℝ)+1)^2 ≤ scaleK a z := by
      linarith only [hh',mul_le_mul_of_nonneg_left hh hd.le,
        mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (scaleK a z)),Nat.cast_nonneg (α := ℝ) (scaleK a z)]
    exact_mod_cast h2
  · have h2 := mul_le_mul_of_nonneg_right hn (exp_pos (a*z)).le
    rw [mul_assoc δ,← exp_add,show (1-a)*z+a*z = z by ring] at h2
    have h3 : (2048:ℝ)*scaleK a z ≤ 2*((i:ℝ)+1)*exp z := by
      linarith only [h2,hu,mul_le_mul_of_nonneg_right hs (exp_pos z).le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (exp_pos z).le,exp_pos z]
    have hh : (2048:ℝ)*scaleK a z ≤ labelFactor i z := h3.trans (Nat.le_ceil _)
    exact_mod_cast hh
  · change z+1 ≤ _
    push_cast
    linarith only [h1,hi,hd]


theorem sharp_schedule (r : Rates δ τ a g)
    (ready : ∀ j ≥ I, Ready δ τ a g (level τ j) j) (hi : I ≤ i)
    (he : 1 ≤ e) (hn : labelFactor i (level τ i)*e ≤ n)
    (ht : 2*t ≤ p) (hp : 4*scaleK a (level τ i)*J < t)
    (hj : 8*(2*(i+1)*e) ≤ J) (hr : (i+1)*(2*(i+1)*e) ≤ J)
    (hl : 3*(J:ℝ) ≤ n*potential g (level τ i) (level τ I)) :
    Schedule p n t (i+1) e J (2*(i+1)*e) := by
  let E := 2*(i+1)*e
  let z := level τ i
  let K := scaleK a z
  have b := ready i hi
  obtain ⟨hk,hf,hz⟩ := start_factors r b
  have hk' : 1 ≤ K := (scaleK_bounds r.positive.2.1 b.pos.le).1
  have hen : e ≤ n := (Nat.le_mul_of_pos_left _
    (show 0 < labelFactor i z by change 2048*K ≤ labelFactor i z at hf; omega)).trans hn
  have he' : e ≤ E := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : J ≤ K*J := Nat.le_mul_of_pos_left _ hk'
  change 4*K*J < t at hp
  change 8*E ≤ J at hj
  change (i+1)*E ≤ J at hr
  rw [mul_assoc] at hp
  have h2 := Nat.mul_le_mul_left K (show 2*J+(i+1)*E ≤ 3*J by omega)
  rw [← mul_assoc K 3 J,mul_comm K 3,mul_assoc 3 K J] at h2
  have h3 : z+1 ≤ δ*E := hz.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ he)) r.eps.le)
  have h4 : (E:ℝ)*exp z ≤ n := by
    have hh : 2*((i:ℝ)+1)*exp z ≤ labelFactor i z := Nat.le_ceil _
    have hu : (labelFactor i z:ℝ)*e ≤ n := by exact_mod_cast hn
    unfold E
    push_cast
    linarith only [hu,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg e)]
  have h5 : (↑(2*J+(i+1)*E:ℕ):ℝ) ≤ 3*J := by exact_mod_cast (show 2*J+(i+1)*E ≤ 3*J by omega)
  have hw : K*(2*J+(i+1)*E)+2*E < p := by omega
  exact schedule_of_fraction (E := E) (by omega) he hen (by omega) (by omega) he'
    (by omega) (by omega) le_rfl hj hr b.start
    (sharp_plan (R := 2*J+(i+1)*E) (s := p-t+(E-1)) r ready hi h3 h4 (by omega) (h5.trans hl)
      (by omega) (by omega) hw)

end
end Paley.Raise

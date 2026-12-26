import PaleySharpGain

/-! Index each step by the dimension left. The cubic potential telescopes. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}
open Real
variable {i I : ℕ}

def level (τ : ℝ) (i : ℕ) := √(4*τ*i)
def scaleK (a z : ℝ) := ⌈exp (a*z)⌉₊
def potential (g z v : ℝ) := exp (g*(z^3-v^3))

structure Rates (δ τ a g : ℝ) : Prop where
  eps : 0 < δ
  small : δ ≤ 1/100
  tau : log 4+60*δ ≤ τ
  slope : 1/2 < a
  pos : 0 < g
  slack : a+6*τ*g < 1

theorem Rates.positive (r : Rates δ τ a g) : 0 < τ ∧ 0 < a ∧ a < 1 ∧ 2*δ < τ := by
  have h := log_pos (show (1:ℝ) < 4 by norm_num)
  have h1 := r.tau
  have h2 := r.eps
  have h3 := r.pos
  have h4 := r.slope
  have h5 := r.slack
  refine ⟨by linarith,by linarith,?_,by linarith⟩
  linarith [mul_pos (show 0 < τ by linarith) h3]

theorem level_sq (ht : 0 < τ) (i : ℕ) : level τ i ^ 2 = 4*τ*i :=
  sq_sqrt (by positivity)

theorem level_move (ht : 0 < τ) (hz : z = level τ (i+1)) (hv : v = level τ i)
    (hd : 0 < δ) (hh : 4*τ ≤ δ*z) :
    0 ≤ v ∧ v ≤ z ∧ z-v ≤ δ ∧ 2*τ ≤ z*(z-v) ∧ z^3-v^3 ≤ 6*τ*z := by
  have h1 : 0 ≤ v := hv.symm ▸ sqrt_nonneg _
  have h2 : v ≤ z := by
    rw [hz,hv,level,level]
    gcongr
    omega
  have h3 : z^2 - v^2 = 4*τ := by
    rw [hz,hv,level_sq ht,level_sq ht,Nat.cast_succ]
    ring
  have h4 : 0 < z := by nlinarith
  refine ⟨h1,h2,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ h4
    nlinarith
  · nlinarith [sq_nonneg (z-v)]
  · linarith only [congrArg (fun x : ℝ => x*z) h3,
      mul_nonneg (sq_nonneg (z-v)) (show 0 ≤ z+2*v by linarith)]

theorem scaleK_bounds (ha : 0 < a) (hz : 0 ≤ z) :
    1 ≤ scaleK a z ∧ exp (a*z) ≤ scaleK a z ∧ (scaleK a z:ℝ) ≤ 2*exp (a*z) := by
  have ht : 1 ≤ exp (a*z) := one_le_exp (by positivity)
  have hl : exp (a*z) ≤ scaleK a z := Nat.le_ceil _
  refine ⟨by exact_mod_cast ht.trans hl,hl,?_⟩
  unfold scaleK
  linarith only [ht,Nat.ceil_lt_add_one (exp_pos (a*z)).le]

end
end Paley.Raise

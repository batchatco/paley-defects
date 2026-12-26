import PaleyPole

/-! Differentiate a grid identity without introducing rational functions.
For a cutoff R the coefficient operator includes the correction s-R. -/
namespace Paley.Norm
open Polynomial Finset
variable {p s R q : ℕ} [Fact p.Prime]

noncomputable def clear (R : ℕ) (u : ZMod p) :
    (ℕ → (ZMod p)[X]) →ₗ[(ZMod p)[X]] (ZMod p)[X] :=
  ∑ i ∈ range (R+1), (X-C (-u))^(R-i) • LinearMap.proj i

theorem clear_apply (f : ℕ → (ZMod p)[X]) (u : ZMod p) :
    clear R u f = ∑ i ∈ range (R+1), f i * (X-C (-u))^(R-i) := by
  simp only [clear,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

noncomputable def dop (s : ℕ) (f : ℕ → (ZMod p)[X]) :=
  fun i => derivative (f i) + rise s f i

theorem clear_dop (s : ℕ) (f : ℕ → (ZMod p)[X]) (hf : f R = 0) (u : ZMod p) :
    let U := X-C (-u)
    U * clear R u (dop s f) = U * derivative (clear R u f) +
      ((s : (ZMod p)[X])-R) * clear R u f := by
  intro U
  have hr : U * clear R u (rise s f) =
      ∑ i ∈ range (R+1), ((s : (ZMod p)[X])-i)*f i * U^(R-i) := by
    rw [clear_apply,sum_range_succ',sum_range_succ (fun i =>
      ((s : (ZMod p)[X])-i)*f i * U^(R-i)) R]
    simp only [rise,zero_mul,add_zero,hf,mul_zero,zero_mul,mul_sum]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show R-i = R-(i+1)+1 by omega,pow_succ]
    unfold U
    ring
  have hd : dop s f = (fun i => derivative (f i)) + rise s f := rfl
  rw [hd,map_add,mul_add,hr,clear_apply,clear_apply,derivative_sum,mul_sum,
    mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases he : i=R
  · subst i; simp [hf]
  have hh : U * derivative (U^(R-i)) = ((R : (ZMod p)[X])-i)*U^(R-i) := by
    rw [← Nat.cast_sub h,show R-i = R-i-1+1 by omega,derivative_pow_succ,
      pow_succ,Nat.cast_add,Nat.cast_one,map_add,map_one,map_natCast]
    unfold U
    rw [derivative_X_sub_C]
    ring
  rw [derivative_mul]
  unfold U at *
  linear_combination -(f i) * hh

noncomputable def partialValue (R : ℕ) (u : ZMod p) (D : Arr p) :=
  fun j => clear R u (fun i => D i j)

noncomputable def rect (R : ℕ) (D : Arr p) (u v : ZMod p) :=
  clear R v (partialValue R u D)

theorem rect_eq {D : Arr p} (h : Supported (R+1) D) (u v : ZMod p) :
    rect R D u v = value R D u v := by
  simp only [rect,partialValue,clear_apply,value]
  refine sum_congr rfl fun j hj => ?_
  apply congrArg (· * (X-C (-v))^(R-j))
  symm
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  rw [mem_range] at hi
  rw [h _ _ (by omega),zero_mul]

theorem rect_step {D : Arr p} (h : Supported R D) (u v : ZMod p) (s : ℕ) :
    let U := X-C (-u)
    let V := X-C (-v)
    U*V*rect R (step s D) u v =
      U*V*derivative (rect R D u v) +
      ((s : (ZMod p)[X])-R)*(U+V)*rect R D u v := by
  intro U V
  let f := partialValue R u D
  have hf : f R = 0 := by
    unfold f partialValue
    rw [show (fun i => D i R) = 0 by funext i; exact h i R (by omega),map_zero]
  have he : U • partialValue R u (step s D) =
      U • dop s f + ((s : (ZMod p)[X])-R) • f := by
    funext j
    let g := fun i => D i j
    have hg := clear_dop s g (h R j (by omega)) u
    have eq : partialValue R u (step s D) j = clear R u (dop s g) + rise s f j := by
      change clear R u (fun i => step s D i j) = _
      cases j with
      | zero =>
        have h0 : (fun i => step s D i 0) = dop s g := by
          funext i; simp [step,rise,dop,g]
        rw [h0,rise,add_zero]
      | succ j =>
        have h1 : (fun i => step s D i (j+1)) = dop s g +
            ((s : (ZMod p)[X])-j) • (fun i => D i j) := rfl
        rw [h1,map_add,map_smul]
        rfl
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,eq,dop]
    change U * (clear R u (dop s g) + rise s f j) =
      U * (derivative (clear R u g) + rise s f j) + _ * clear R u g
    rw [mul_add,hg]
    unfold U
    ring
  have he' := congrArg (clear R v) he
  rw [map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he'
  have hv := clear_dop s f hf v
  change U*V*clear R v (partialValue R u (step s D)) =
    U*V*derivative (clear R v f) + _ * _ * clear R v f
  unfold V
  linear_combination (X-C (-v)) * he' + U * hv
end Paley.Norm

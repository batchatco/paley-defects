import PaleyStart

/-! The common factor in the grid identity makes the correction in the
derivative operator cancel. The remaining functions lie in a fixed span. -/
namespace Paley.Norm
open Polynomial Finset Matrix
variable {p t h e J R s n k : ℕ} [Fact p.Prime]

theorem common_deriv (u v : ZMod p) :
    let U := X+C u
    let V := X+C v
    U*V * derivative (common t h R u v) =
      (↑(R+t-h) : (ZMod p)[X]) * (U+V) * common t h R u v := by
  intro U V
  unfold common
  generalize R+t-h = m
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow_succ,derivative_mul,derivative_X_add_C,derivative_X_add_C,
      pow_succ,Nat.cast_succ,map_add,map_one,map_natCast]
    unfold U V
    ring

theorem step_image {A : Arr p} (ha : Supported R A)
    (u v : ZMod p) (hs : s = p-t+h) (ht : h ≤ t) (hp : t ≤ p)
    {g : (ZMod p)[X]} (he : gridL R u v A = common t h R u v * g) :
    gridL R u v (step s A) = common t h R u v * derivative g := by
  have h1 := rect_step ha u v s
  simp only [map_neg,sub_neg_eq_add,← gridL_apply] at h1
  rw [he,derivative_mul] at h1
  have hc : ((s : (ZMod p)[X])-R) = -↑(R+t-h) := by
    rw [hs,Nat.cast_add,Nat.cast_sub hp,Nat.cast_sub (by omega : h ≤ R+t),
      Nat.cast_add,CharP.cast_eq_zero (ZMod p)[X] p]
    ring
  rw [hc] at h1
  apply mul_left_cancel₀ (mul_ne_zero (X_add_C_ne_zero u) (X_add_C_ne_zero v))
  have hd := common_deriv (t := t) (h := h) (R := R) u v
  dsimp only at hd
  linear_combination h1 + g * hd

theorem iter_image {A : Arr p} (ha : Supported J A) (hr : J+n ≤ R)
    (u v : ZMod p) (hs : s = p-t+h) (ht : h ≤ t) (hp : t ≤ p)
    {g : (ZMod p)[X]} (he : gridL R u v A = common t h R u v * g) :
    gridL R u v ((step s)^[n] A) = common t h R u v * derivative^[n] g := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' derivative]
    apply step_image _ u v hs ht hp (ih (by omega))
    exact fun i j h => ha.iter s n _ _ (by omega)

abbrev Grid (B : Finset (ZMod p)) := B × B

noncomputable def mono (B : Finset (ZMod p)) (l : Small e) (y : Grid B) : (ZMod p)[X] :=
  C (y.1.val ^ l.1.val * y.2.val ^ l.2.val)

noncomputable def images (B : Finset (ZMod p)) (e : ℕ) :=
  Submodule.span (ZMod p)[X] (Set.range (mono B (e := e)))

variable {B : Finset (ZMod p)}

theorem images_derivative {f : Grid B → (ZMod p)[X]} (hf : f ∈ images B e) (n : ℕ) :
    (fun y => derivative^[n] (f y)) ∈ images B e := by
  obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)[X]).mp hf
  have he (m : ℕ) : (fun y => derivative^[m] (f y)) =
      ∑ l, derivative^[m] (g l) • mono B l := by
    induction m with
    | zero => exact hg.symm
    | succ m ih =>
      funext y
      have h := congrFun ih y
      rw [Function.iterate_succ_apply',h]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mono,derivative_sum,
        derivative_mul,derivative_C,mul_zero,add_zero,Function.iterate_succ_apply']
  rw [he]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨l,rfl⟩)

def pair (y : Grid B) : Fin 2 → ZMod p := ![y.1.val,y.2.val]

omit [Fact p.Prime] in
theorem pair_mem (y : Grid B) (i : Fin 2) : pair y i ∈ B := by
  refine Fin.cases y.1.property (fun j => ?_) i
  rw [show j = 0 from Subsingleton.elim _ _]
  exact y.2.property

theorem images_box (B : Finset (ZMod p)) (Q : Box p e) (hk : k < e) :
    (fun y : Grid B => (X+C y.2.val)^k * boxValue Q (pair y)) ∈ images B e := by
  -- Expand (T+v)^k using coefficients of (Y+T)^k, not (Y-T)^k.
  let a := fun m => ((X+C X)^k : (ZMod p)[X][X]).coeff m
  let L := fun (i j : Fin e) (m : Fin (k+1)) =>
    (Q i j * a m.val) • mono B
      ((⟨i.val,by omega⟩,⟨j.val+m.val,by omega⟩) : Small e)
  have he : (fun y : Grid B => (X+C y.2.val)^k * boxValue Q (pair y)) =
      ∑ i, ∑ j, ∑ m, L i j m := by
    funext y
    have hv : (X+C y.2.val)^k = ∑ m : Fin (k+1), a m.val * (C y.2.val)^m.val := by
      rw [Fin.sum_univ_eq_sum_range (fun m => a m * C y.2.val ^ m)]
      unfold a
      rw [← eval_eq_sum_range' (by rw [natDegree_pow_X_add_C]; omega :
        ((X+C X)^k : (ZMod p)[X][X]).natDegree < k+1),eval_pow,eval_add,eval_C,eval_X,add_comm]
    simp only [boxValue,hv,Finset.sum_apply]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [sum_mul]
    refine sum_congr rfl fun m _ => ?_
    change _ * (Q i j * C (y.1.val^i.val * y.2.val^j.val)) =
      Q i j * a m.val * C (y.1.val^i.val * y.2.val^(j.val+m.val))
    rw [pow_add,map_mul,map_mul,map_mul,map_pow _ _ m.val]
    ring
  rw [he]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun m _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
end Paley.Norm

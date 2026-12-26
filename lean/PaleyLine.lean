import PaleySliceCost
import PaleyGridCost

/-! Restrict a normalized coefficient layer to a line parallel to one
coordinate. The two polynomial indeterminates are T and the free index. -/
namespace Paley.Growing
open Finset MvPolynomial
noncomputable section
variable {p b P : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ] [DecidableEq σ]

def shift (i : σ) (β : σ → ℕ) (j : ℕ) (t : σ) := if t = i then j else β t
def rest (i : σ) (β : σ → ℕ) := ∑ t ∈ univ.erase i, β t

theorem shift_sum (i : σ) (β : σ → ℕ) (j : ℕ) :
    ∑ t, shift i β j t = rest i β + j := by
  rw [← sum_erase_add univ _ (mem_univ i),show shift i β j i = j by simp [shift]]
  exact congrArg (· + j) (sum_congr rfl fun t ht => ite_eq_right (mem_erase.mp ht).1)

theorem onPlane_eval (i : σ) (β : σ → ℕ) {q a : ℕ} (hr : rest i β + a ≤ q)
    (f : MvPolynomial σ (ZMod p)) :
    eval (fun t => (β t : ZMod p)) (onPlane i ((q : ZMod p)-a) f) =
    eval (fun t => (shift i β (q-rest i β-a) t : ZMod p)) f := by
  let x := fun t => (β t : ZMod p)
  have hx : eval x (plane σ ((q : ZMod p)-a)) =
      (rest i β : ZMod p) + x i - (q-a : ZMod p) := by
    rw [plane,map_sub,map_sum,eval_C,← sum_erase_add univ _ (mem_univ i)]
    simp only [eval_X,rest,Nat.cast_sum,x]
  induction f using MvPolynomial.induction_on with
  | C c => rw [show onPlane i ((q : ZMod p)-a) (C c) = C c from aeval_C _ _,eval_C,eval_C]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f t hf =>
    rw [map_mul,map_mul,map_mul,hf,eval_X,onPlane,aeval_X]
    by_cases he : t = i
    · subst t
      change _ * eval x _ = _
      rw [ite_eq_left rfl,map_sub,eval_X,hx,shift,ite_eq_left rfl,
        Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      ring
    simp [he,shift]

def lineVars (p : ℕ) [Fact p.Prime] (i : σ) (β : σ → ℕ) (t : σ) :
    Polynomial (ZMod p) := if t = i then Polynomial.X else ↑(β t)

def line (i : σ) (β : σ → ℕ) (f : MvPolynomial σ (ZMod p)) :=
  aeval (lineVars p i β) f

theorem line_degree (i : σ) (β : σ → ℕ) {f : MvPolynomial σ (ZMod p)}
    (hd : f.degreeOf i ≤ b) : (line i β f).natDegree ≤ b := by
  unfold line
  rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simpa [lineVars,Polynomial.natDegree_pow] using degreeOf_le_iff.mp hd m hm
  · intro j _ hj
    simp only [lineVars,ite_eq_right hj,Polynomial.natDegree_pow,
      Polynomial.natDegree_natCast,mul_zero]

omit [Fintype σ] in
theorem line_eval (i : σ) (β : σ → ℕ) (f : MvPolynomial σ (ZMod p)) (j : ℕ) :
    (line i β f).eval (j : ZMod p) =
      eval (fun t => (shift i β j t : ZMod p)) f := by
  unfold line
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,eval_C]; exact Polynomial.eval_C
  | add f g hf hg => rw [map_add,Polynomial.eval_add,map_add,hf,hg]
  | mul_X f t hf =>
    rw [map_mul,Polynomial.eval_mul,map_mul,hf,aeval_X,eval_X]
    simp only [lineVars,shift]
    split <;> simp

def layerValue (f : Fin (P+1) → MvPolynomial σ (ZMod p)) (y : σ → ℕ) :=
  ∑ t, Polynomial.C (eval (fun i => (y i : ZMod p)) (f t)) * Polynomial.X^t.val

def indexPoly (i : σ) (β : σ → ℕ) (f : Fin (P+1) → MvPolynomial σ (ZMod p)) :=
  ∑ t, (line i β (f t)).map Polynomial.C * Polynomial.C (Polynomial.X^t.val)

theorem index_degree (i : σ) (β : σ → ℕ) {f : Fin (P+1) → MvPolynomial σ (ZMod p)}
    (hd : ∀ t, (f t).degreeOf i ≤ b) :
    (indexPoly i β f).natDegree ≤ b := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro t _
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, add_zero]
  exact Polynomial.natDegree_map_le.trans (line_degree i β (hd t))

omit [Fintype σ] in
theorem index_eval (i : σ) (β : σ → ℕ) (f : Fin (P+1) → MvPolynomial σ (ZMod p))
    (j : ℕ) : (indexPoly i β f).eval (j : Polynomial (ZMod p)) =
      layerValue f (shift i β j) := by
  rw [indexPoly,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun t _ => ?_
  rw [Polynomial.eval_mul,Polynomial.eval_C,← line_eval,Polynomial.eval_map,← map_natCast Polynomial.C,Polynomial.eval₂_at_apply]

omit [Fintype σ] [DecidableEq σ] in
theorem layer_degree (f : Fin (P+1) → MvPolynomial σ (ZMod p)) (y : σ → ℕ) :
    (layerValue f y).natDegree ≤ P := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro t _
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)

omit [Fintype σ] [DecidableEq σ] in
theorem layer_coeff (f : Fin (P+1) → MvPolynomial σ (ZMod p)) (y : σ → ℕ)
    (t : Fin (P+1)) :
    (layerValue f y).coeff t.val = eval (fun i => (y i : ZMod p)) (f t) := by
  rw [layerValue,Polynomial.finsetSum_coeff,sum_eq_single_of_mem t (mem_univ _)]
  · rw [Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right (fun he => hj (Fin.ext he.symm))]
end
end Paley.Growing

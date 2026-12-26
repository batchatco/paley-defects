import PaleyDifferentiate

/-! Each derivative raises the layer by at most one. After division by
the binomial weights the degree in the layer index does not grow. -/
namespace Paley.Norm
open Polynomial Finset
variable {p s q b l : ℕ} [Fact p.Prime]

noncomputable def atom (s l : ℕ) (g : (ZMod p)[X]) : Arr p := fun i j =>
  if i+j = l then C ((s.choose j : ZMod p) * (↑(s.choose i) * g.eval (j : ZMod p))) else 0

theorem atom_mem (hl : l < q) {g : (ZMod p)[X]} (hg : g.natDegree ≤ b) :
    atom s l g ∈ space p s q b := by
  have he : atom s l g =
      ∑ k : Fin (b+1), C (g.coeff k) • col p s ((⟨l,hl⟩,k) : Tags q b) := by
    funext i j
    simp only [atom,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col,mon]
    split
    next h =>
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hg),← Fin.sum_univ_eq_sum_range]
      simp only [mul_sum,map_sum,map_mul]
      apply sum_congr rfl
      intro k _
      ring
    next h => simp
  rw [he]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨l,hl⟩,k),rfl⟩)

theorem col_atom (u : Tags q b) : col p s u = atom s u.1 (X^u.2.val) := by
  funext i j
  simp [col,mon,atom,apply_ite C]

theorem enlarge {D : Arr p} (h : D ∈ space p s q b) {R : ℕ} (hr : q ≤ R) :
    D ∈ space p s R b := by
  refine (Submodule.span_le.mpr ?_ : space p s q b ≤ space p s R b) h
  rintro _ ⟨u,rfl⟩
  rw [col_atom]
  exact atom_mem (u.1.isLt.trans_le hr) (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ u.2.isLt)

theorem space_support {D : Arr p} (h : D ∈ space p s q b) : Supported q D := by
  obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)[X]).mp h
  intro i j hij
  rw [← hx]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_eq_zero
  intro u _
  simp [col,mon,show i+j ≠ u.1.val by omega]

theorem next_choose {K : Type*} [CommRing K] (s i : ℕ) :
    ((s : K)-i) * ↑(s.choose i) = ↑(s.choose (i+1)) * ↑(i+1) := by
  by_cases h : i ≤ s
  · rw [← Nat.cast_sub h,← Nat.cast_mul,← Nat.cast_mul,Nat.choose_succ_right_eq,mul_comm]
  · rw [Nat.choose_eq_zero_of_lt (by omega : s < i),Nat.choose_eq_zero_of_lt
      (by omega : s < i+1)]
    simp

noncomputable def nextPoly (l : ℕ) (g : (ZMod p)[X]) :=
  (↑(l+1) : (ZMod p)[X]) * g + X * (taylor (-1) g - g)

theorem next_degree (g : (ZMod p)[X]) :
    (nextPoly l g).natDegree ≤ g.natDegree := by
  by_cases hg : g = 0
  · simp [hg,nextPoly]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by rw [natDegree_natCast,zero_add])
  by_cases he : taylor (-1) g - g = 0
  · simp [he]
  have ht := degree_sub_lt_right (degree_taylor g (-1)) hg (leadingCoeff_taylor _ _)
  rw [degree_eq_natDegree hg,← natDegree_lt_iff_degree_lt he] at ht
  exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)

theorem atom_step (g : (ZMod p)[X]) :
    step s (atom s l g) = atom s (l+1) (nextPoly l g) := by
  funext i j
  have h0 : derivative (atom s l g i j) = 0 := by
    unfold atom; split <;> simp
  rw [step,h0,zero_add]
  by_cases h : i+j = l+1
  · have hx : rise s (fun r => atom s l g r j) i =
        C ((s.choose j : ZMod p) * (↑(s.choose i) * (i*g.eval (j : ZMod p)))) := by
      cases i with
      | zero => simp [rise]
      | succ i =>
        rw [rise,atom,ite_eq_left (by omega),← map_natCast (C : ZMod p →+* (ZMod p)[X]),
          ← map_natCast (C : ZMod p →+* (ZMod p)[X]),← map_sub,← map_mul]
        congr 1
        linear_combination (↑(s.choose j) * g.eval (j : ZMod p)) * next_choose (K := ZMod p) s i
    have hy : rise s (atom s l g i) j =
        C ((s.choose j : ZMod p) * (↑(s.choose i) * (j*g.eval ((j : ZMod p)-1)))) := by
      cases j with
      | zero => simp [rise]
      | succ j =>
        rw [rise,atom,ite_eq_left (by omega),← map_natCast (C : ZMod p →+* (ZMod p)[X]),
          ← map_natCast (C : ZMod p →+* (ZMod p)[X]),← map_sub,← map_mul]
        rw [Nat.cast_succ,add_sub_cancel_right]
        congr 1
        have hh := next_choose (K := ZMod p) s j
        rw [Nat.cast_add,Nat.cast_one] at hh
        linear_combination (↑(s.choose i) * g.eval (j : ZMod p)) * hh
    rw [hx,hy,atom,ite_eq_left h,← map_add,nextPoly,eval_add,eval_mul,eval_natCast,
      eval_mul,eval_X,eval_sub,taylor_eval,← sub_eq_add_neg,← h,Nat.cast_add]
    congr 1
    ring
  · conv_rhs => unfold atom; rw [ite_eq_right h]
    have hx : rise s (fun r => atom s l g r j) i = 0 := by
      cases i with
      | zero => rfl
      | succ i => rw [rise,atom,ite_eq_right (by omega),mul_zero]
    rw [hx,zero_add]
    cases j with
    | zero => rfl
    | succ j => rw [rise,atom,ite_eq_right (by omega),mul_zero]

theorem step_add (s : ℕ) (A B : Arr p) : step s (A+B) = step s A + step s B := by
  funext i j
  cases i <;> cases j <;>
    simp only [step,Pi.add_apply,map_add,rise,mul_add] <;> ring

theorem step_smul (s : ℕ) (c : (ZMod p)[X]) (A : Arr p) :
    step s (c • A) = derivative c • A + c • step s A := by
  funext i j
  cases i <;> cases j <;>
    simp only [step,Pi.smul_apply,Pi.add_apply,smul_eq_mul,derivative_mul,rise] <;> ring

theorem step_mem {D : Arr p} (h : D ∈ space p s q b) :
    step s D ∈ space p s (q+1) b := by
  unfold space at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    rw [col_atom,atom_step]
    apply atom_mem (by omega)
    exact (next_degree _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ u.2.isLt)
  | zero =>
    have hz : step s (0 : Arr p) = 0 := by
      funext i j; cases i <;> cases j <;> simp [step,rise]
    rw [hz]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [step_add]; exact Submodule.add_mem _ hx hy
  | smul c x hx h =>
    rw [step_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (enlarge hx (by omega)))
      (Submodule.smul_mem _ _ h)

theorem iterate_mem {D : Arr p} (h : D ∈ space p s q b) (n : ℕ) :
    (step s)^[n] D ∈ space p s (q+n) b := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_mem ih
end Paley.Norm

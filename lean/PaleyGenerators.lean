import PaleyRect

/-! Monomial generators of the separate-degree space in Section 7.
σ indexes all variables except the first. The common exponent box R
also indexes the smaller space, padded by zeros outside its cutoff M. -/
namespace Paley.Growing
open MvPolynomial Finset Module
noncomputable section
variable {p R E M : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ]

abbrev Box (σ : Type*) (R : ℕ) := σ → Fin R
abbrev Tag (σ : Type*) (R E : ℕ) := Fin R × Fin E × Box σ E
def coords (i : Box σ R) (j : σ) := (i j).val
def size (i : Box σ R) := total coords i

omit [Fintype σ] in
theorem coords_inj : Function.Injective (coords : Box σ R → σ → ℕ) :=
  fun _ _ he => funext fun j => Fin.ext (congrFun he j)

theorem coords_cover {q : ℕ} (hq : q < R) (y : σ → ℕ) (hy : ∑ j, y j ≤ q) :
    ∃ i : Box σ R, coords i = y := by
  have h (j : σ) : y j < R :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)).trans_lt (hy.trans_lt hq)
  exact ⟨fun j => ⟨y j,h j⟩,rfl⟩

def shape (p : ℕ) [Fact p.Prime] (t : Tag σ R E) : MvPolynomial σ (ZMod p) :=
  (-plane σ (t.1.val : ZMod p)) ^ t.2.1.val * ∏ j, X j ^ (t.2.2 j).val

def powers (p : ℕ) [Fact p.Prime] (e : Box σ E) (i : Box σ R) :=
  ∏ j, ((i j).val : ZMod p) ^ (e j).val

def bin (p s : ℕ) [Fact p.Prime] (i : Box σ R) :=
  ∏ j, (↑(s.choose (i j).val) : ZMod p)

def atom (p s : ℕ) [Fact p.Prime] (t : Tag σ R E) (a : ℕ) (i : Box σ R) :=
  if a+size i = t.1.val then bin p s i * (↑(s.choose a) *
    ((a : ZMod p)^t.2.1.val * powers p t.2.2 i)) else 0

def smallAtom (p s R : ℕ) [Fact p.Prime] (t : Fin M × Box σ E) (i : Box σ R) :=
  if size i = t.1.val then bin p s i * powers p t.2 i else 0

def smallSpace (p s R M E : ℕ) [Fact p.Prime] (σ : Type*) [Fintype σ] :=
  Submodule.span (ZMod p) (Set.range (smallAtom (σ := σ) (M := M) (E := E) p s R))

theorem atom_small (s M : ℕ) (t : Tag σ R E) (a : ℕ) :
    (fun i => if size i < M then atom p s t a i else 0) ∈ smallSpace p s R M E σ := by
  by_cases h : a ≤ t.1.val ∧ t.1.val-a < M
  · let z : Fin M × Box σ E := (⟨t.1.val-a,h.2⟩,t.2.2)
    have hz : smallAtom p s R z ∈ smallSpace p s R M E σ := Submodule.subset_span ⟨z,rfl⟩
    convert Submodule.smul_mem _ ((s.choose a : ZMod p) * (a : ZMod p)^t.2.1.val) hz using 1
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,atom,smallAtom,z]
    split_ifs <;> first | omega | ring
  · convert (smallSpace p s R M E σ).zero_mem using 1
    funext i
    simp only [atom,Pi.zero_apply]
    split_ifs <;> first | omega | rfl

theorem atom_eval (s : ℕ) (t : Tag σ R E) (a : ℕ) (i : Box σ R) :
    atom p s t a i = bin p s i * (↑(s.choose a) *
      eval (fun j => ((i j).val : ZMod p))
        (if a+size i = t.1.val then shape p t else 0)) := by
  unfold atom
  split
  · rename_i h
    have he : eval (fun j => ((i j).val : ZMod p)) (-plane σ (t.1.val : ZMod p)) =
        (a : ZMod p) := by
      simp only [plane,map_neg,map_sub,map_sum,eval_X,eval_C,← h,Nat.cast_add,
        size,total,Nat.cast_sum,coords]
      ring
    rw [shape,map_mul,map_pow,he,map_prod]
    simp only [map_pow,eval_X,powers]
  · simp

variable [DecidableEq σ]
omit [DecidableEq σ] in
theorem shape_degree (t : Tag σ R E) (i : σ) :
    degreeOf i (shape p t) ≤ 2*E-2 := by
  apply (degreeOf_mul_le _ _ _).trans
  have h := degreeOf_pow_le i (-plane σ (t.1.val : ZMod p)) t.2.1.val
  rw [degreeOf_neg,degree_plane,mul_one] at h
  apply (Nat.add_le_add h (degreeOf_prod_le _ _ _)).trans
  rw [sum_eq_single_of_mem i (mem_univ _),degreeOf_X_self_pow]
  · omega
  intro j _ hj
  rw [degreeOf_X_pow_of_ne _ (Ne.symm hj)]

theorem shape_slice (t : Tag σ R E) (i : σ) :
    sliceDegree i (2*E-2) (shape p t) := by
  intro a j
  rw [shape,map_mul,map_pow,map_neg,onPlane_plane,map_prod]
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add (degreeOf_pow_le _ _ _) (degreeOf_prod_le _ _ _)).trans
  rw [degreeOf_neg,degreeOf_C,mul_zero,zero_add,← sum_erase_add univ _ (mem_univ i)]
  have h : (∑ k ∈ univ.erase i, degreeOf j (onPlane i a (X k ^ (t.2.2 k).val))) ≤
      (t.2.2 j).val := by
    apply (sum_le_sum (g := fun k => if k = j then (t.2.2 j).val else 0) ?_).trans
    · rw [sum_ite_eq']; split <;> omega
    intro k hk
    rw [map_pow,onPlane,aeval_X,ite_eq_right (mem_erase.mp hk).1]
    split
    · subst k; rw [degreeOf_X_self_pow]
    · rename_i h; rw [degreeOf_X_pow_of_ne _ (Ne.symm h)]
  rw [map_pow,onPlane,aeval_X,ite_eq_left rfl]
  have he : degreeOf j (X i - plane σ a) ≤ 1 := by
    refine (degreeOf_sub_le _ _ _).trans ?_
    rw [degreeOf_X,degree_plane]; split <;> decide
  apply (Nat.add_le_add h (degreeOf_pow_le _ _ _)).trans
  have := Nat.mul_le_mul_left (t.2.2 i).val he
  omega
end
end Paley.Growing

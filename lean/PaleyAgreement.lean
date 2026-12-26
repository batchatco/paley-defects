import PaleyFourteen

/-! Low-degree polynomial images on the grid, with a common clearing power. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

abbrev Values (p d : ℕ) [Fact p.Prime] := (Fin d → ZMod p) → (ZMod p)[X]
def term (p : ℕ) [Fact p.Prime] (a : Tail d E) : Values p d :=
  fun v => ∏ i, node (v i) ^ (a i).val

def images (p d E : ℕ) [Fact p.Prime] :=
  Submodule.span (ZMod p)[X] (Set.range (term (d := d) (E := E) p))

def diff (g : Values p d) : Values p d := fun v => derivative (g v)

def down (a : Tail d E) (i : Fin d) : Tail d E := fun j =>
  ⟨(a j).val - (unitV i j), (Nat.sub_le _ _).trans_lt (a j).isLt⟩

theorem term_diff (a : Tail d E) :
    diff (term p a) = ∑ i, ((a i).val : (ZMod p)[X]) • term p (down a i) := by
  funext v
  rw [diff,term,derivative_prod_finset,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have hh : (∏ j ∈ univ.erase i, node (v j) ^ (down a i j).val) =
      (∏ j ∈ univ.erase i, node (v j) ^ (a j).val) :=
    prod_congr rfl fun j hj => by simp [down,unitV,(mem_erase.mp hj).1]
  rw [Pi.smul_apply,smul_eq_mul,term,← prod_erase_mul univ
    (fun j => node (v j) ^ (down a i j).val) (mem_univ i),hh,derivative_pow,
    map_natCast,show derivative (node (v i)) = 1 by simp [node],
    show (down a i i).val = (a i).val-1 by simp [down,unitV]]
  ring

theorem images_diff {g : Values p d} (hg : g ∈ images p d E) : diff g ∈ images p d E := by
  unfold images at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [term_diff]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  | zero =>
    rw [show diff (0 : Values p d) = 0 by funext v; simp [diff]]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show diff (x+y) = diff x + diff y by funext v; simp [diff]]
    exact Submodule.add_mem _ hx hy
  | smul c x hx ih =>
    rw [show diff (c • x) = derivative c • x + c • diff x by
      funext v; simp [diff,derivative_mul]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ ih)

theorem images_mul {g : Values p d} (hg : g ∈ images p d E) (b : V d) :
    (fun v => g v * extra v h b) ∈ images p d (E+h) := by
  unfold images at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    let z : Tail d (E+h) := fun i => ⟨(a i).val + (h-b i),
      Nat.add_lt_add_of_lt_of_le (a i).isLt (Nat.sub_le _ _)⟩
    apply Submodule.subset_span
    exact ⟨z,by funext v; simp only [term,extra,z,pow_add,prod_mul_distrib]⟩
  | zero =>
    simp only [Pi.zero_apply,zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ ih =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]; exact Submodule.smul_mem _ c ih

def agree (B : Finset (ZMod p)) (s E R L : ℕ) (f : Arr p d) :=
  f ∈ space p d s E R ∧ ∃ g ∈ images p d E, ∀ v : Fin d → ZMod p, (∀ i, v i ∈ B) →
    test R v f = nodes v ^ L * g v


variable {B : Finset (ZMod p)} {L : ℕ} {f : Arr p d}

theorem agree.raised (hf : agree B s E R L f)
    (hc : (s : (ZMod p)[X]) + ↑L = ↑R) : agree B s E (R+1) (L+1) (op s f) := by
  obtain ⟨hf,g,hg,hz⟩ := hf
  refine ⟨op_mem hf,diff g,images_diff hg,?_⟩
  intro v hv
  rw [op_test v (space_short hf),hz v hv,derivative_mul,diff,pow_succ]
  have hd : nodes v * derivative (nodes v ^ L) =
      (L : (ZMod p)[X]) * (nodes v)^L * derivative (nodes v) := by
    cases L with
    | zero => simp
    | succ n =>
      rw [derivative_pow,map_natCast,Nat.succ_sub_one,pow_succ]; ring
  rw [← hc]
  linear_combination g v * hd

theorem extra_split (v : Fin d → ZMod p) {b : V d} (hb : ∀ i, b i ≤ h) (l : ℕ) :
    extra v (h+l) b = nodes v ^ l * extra v h b := by
  rw [extra,nodes,extra,← prod_pow,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_add,show h+l-b i = l+(h-b i) by have := hb i; omega]

theorem agree.shift (hf : agree B s E R L f) {M : ℕ} {b : V d}
    (hp : s+h < p) (hb : ∀ i, b i ≤ h) (hw : R+wt b ≤ M) (hm : M ≤ s)
    (l : ℕ) (hr : M = R+(h+l)) :
    agree B (s+h) (E+h) M (L+l) (move b f) := by
  obtain ⟨hf,g,hg,hz⟩ := hf
  refine ⟨move_mem hf hp hb hw hm,_,images_mul (h := h) hg b,?_⟩
  intro v hv
  rw [hr,move_test v (space_short hf) (fun i => (hb i).trans (Nat.le_add_right _ l)),
    hz v hv,extra_split v hb,pow_add]
  ring

end
end Paley.Raise

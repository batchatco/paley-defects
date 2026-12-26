import PaleyRaiseLayer

/-! Binomial change of normalization for every coordinate, including zero shifts. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

def adjusted (s h b : ℕ) (g : (ZMod p)[X]) :=
  C (((s+h).descFactorial h : ZMod p)⁻¹) *
  ((descPochhammer (ZMod p) b) *
   (descPochhammer (ZMod p) (h-b)).comp (((s+h : ℕ) : (ZMod p)[X]) - X)) *
    taylor (-(b : ZMod p)) g

theorem adjusted_degree {b : ℕ} (hb : b ≤ h) {g : (ZMod p)[X]} (hg : g.natDegree < E) :
    (adjusted s h b g).natDegree < E+h := by
  have hl : ((↑(s+h : ℕ) : (ZMod p)[X])-X).natDegree ≤ 1 :=
    natDegree_sub_le _ _ |>.trans (by rw [natDegree_natCast,natDegree_X]; decide)
  unfold adjusted
  apply natDegree_mul_le.trans_lt
  apply (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add_left
    (natDegree_mul_le.trans (Nat.add_le_add_left
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hl)) _)) _)) le_rfl).trans_lt
  rw [natDegree_C,descPochhammer_natDegree,descPochhammer_natDegree,natDegree_taylor]
  omega

theorem adjusted_eval {b j : ℕ} (hp : s+h < p) (hb : b ≤ h) (hj : j ≤ s)
    (g : (ZMod p)[X]) :
    coeffAt (s+h) (adjusted s h b g) j =
      if b ≤ j then coeffAt s g (j-b) else 0 := by
  have hn : ((s+h).descFactorial h : ZMod p) ≠ 0 := by
    have h0 := (unit_factor hp (k := (s+h).descFactorial h)
      ⟨(s+h-h).factorial, by rw [mul_comm,Nat.factorial_mul_descFactorial (by omega)]⟩).ne_zero
    intro hh
    exact h0 (by rw [← map_natCast (C : ZMod p →+* (ZMod p)[X]),hh,map_zero])
  simp only [coeffAt,adjusted,eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_natCast,
    ← Nat.cast_sub (by omega : j ≤ s+h),descPochhammer_eval_eq_descFactorial,taylor_eval]
  split
  · rename_i hbj
    rw [Nat.cast_sub hbj,sub_eq_add_neg]
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) (falling_ratio hj hbj hb)
    simp only [Nat.cast_mul] at hh
    field_simp
    rw [hh]; ring
  · rename_i hbj
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hbj)]

theorem move_layer (b : V d) (g : Fin d → (ZMod p)[X]) {q : ℕ}
    (hp : s+h < p) (hb : ∀ i, b i ≤ h) (hq : q+wt b ≤ s) :
    move b (layer s q g) =
      layer (s+h) (q+wt b) (fun i => adjusted s h (b i) (g i)) := by
  funext a
  by_cases hw : wt a = q+wt b
  · rw [layer,ite_eq_left hw]
    have he (i) := adjusted_eval hp (hb i) ((wt_ge a i).trans (hw.le.trans hq)) (g i)
    by_cases hba : b ≤ a
    · have ha : a-b+b = a := by funext i; exact Nat.sub_add_cancel (hba i)
      have hd := wt_add (a-b) b
      rw [ha] at hd
      rw [move,ite_eq_left hba,layer,ite_eq_left (by omega)]
      exact congrArg C (prod_congr rfl fun i _ => by rw [he i,ite_eq_left (hba i)]; rfl)
    · rw [move,ite_eq_right hba]
      obtain ⟨i,hi⟩ : ∃ i, ¬ b i ≤ a i := not_forall.mp hba
      rw [prod_eq_zero (mem_univ i) (by rw [he i,ite_eq_right hi]),map_zero]
  rw [layer,ite_eq_right hw,move]
  split
  · rename_i hba
    have ha : a-b+b = a := by funext i; exact Nat.sub_add_cancel (hba i)
    have hd := wt_add (a-b) b
    rw [ha] at hd
    rw [layer,ite_eq_right (by omega)]
  rfl


theorem move_mem {f : Arr p d} {b : V d} {M : ℕ} (hf : f ∈ space p d s E R)
    (hp : s+h < p) (hb : ∀ i, b i ≤ h) (hr : R+wt b ≤ M) (hm : M ≤ s) :
    move b f ∈ space p d (s+h) (E+h) M := by
  unfold space at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨q,hq,g,hg,rfl⟩ := hf
    rw [move_layer b g hp hb (by omega)]
    exact layer_mem (by omega) (fun i => adjusted_degree (hb i) (hg i))
  | zero =>
    rw [show move b (0 : Arr p d) = 0 by funext a; simp [move]]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show move b (x+y) = move b x + move b y by
      funext a; simp only [move,Pi.add_apply]; split <;> simp]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show move b (c • x) = c • move b x by
      funext a; simp only [move,Pi.smul_apply]; split <;> simp]
    exact Submodule.smul_mem _ _ hx

def solution (B : Finset (ZMod p)) (s E R : ℕ) (f : Arr p d) :=
  f ∈ space p d s E R ∧ vanishes B R f

theorem solution.op_step {B : Finset (ZMod p)} {f : Arr p d} (hf : solution B s E R f) :
    solution B s E (R+1) (op s f) :=
  ⟨op_mem hf.1, op_grid (space_short hf.1) hf.2⟩

theorem solution.shift {B : Finset (ZMod p)} {f : Arr p d} {b : V d} {M : ℕ}
    (hf : solution B s E R f) (hp : s+h < p) (hb : ∀ i, b i ≤ h)
    (hr : R+wt b ≤ M) (hm : M ≤ s) :
    solution B (s+h) (E+h) M (move b f) := by
  refine ⟨move_mem hf.1 hp hb hr hm,?_⟩
  have he := move_grid (h := M-R) (b := b) (space_short hf.1) hf.2
    (fun i => (wt_ge b i).trans (by omega))
  rwa [Nat.add_sub_of_le (by omega : R ≤ M)] at he

end
end Paley.Raise

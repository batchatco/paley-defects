import PaleyRaise

/-! Grid identities with the positive T derivative convention. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

variable {f : Arr p d} {b : V d} {M : ℕ} (v : Fin d → ZMod p)

def extra (v : Fin d → ZMod p) (h : ℕ) (b : V d) :=
  ∏ i, node (v i)^(h-b i)

theorem move_test (hf : short R f) (hb : ∀ i, b i ≤ h) :
    test (R+h) v (move b f) = test R v f * extra v h b := by
  rw [test,test,Finset.sum_mul]
  symm
  apply sum_of_injOn (fun a => a+b) (fun a _ y _ he => add_right_cancel he)
  · intro a ha
    exact cube_iff.mpr fun i => Nat.add_lt_add_of_lt_of_le (cube_iff.mp ha i) (hb i)
  · intro a _ ha
    rw [move]
    split
    · rename_i hba
      have hn : f (a-b) = 0 := by
        by_contra hn
        exact ha ⟨a-b,hf.inside _ hn,show a-b+b = a by funext i; exact Nat.sub_add_cancel (hba i)⟩
      rw [hn,zero_mul]
    exact zero_mul _
  · intro a ha
    rw [move_add,mul_assoc,denom,extra,← prod_mul_distrib,denom]
    congr 1
    exact prod_congr rfl fun i _ => by
      rw [← pow_add,Pi.add_apply,show R-a i+(h-b i)=R+h-(a i+b i) by
        have := cube_iff.mp ha i; have := hb i; omega]

theorem move_grid {B : Finset (ZMod p)} (hf : short R f) (hz : vanishes B R f)
    (hb : ∀ i, b i ≤ h) : vanishes B (R+h) (move b f) := by
  intro v hv
  rw [move_test v hf hb,hz v hv,zero_mul]

def nodes (v : Fin d → ZMod p) := ∏ i, node (v i)
def others (v : Fin d → ZMod p) (i : Fin d) := ∏ j ∈ univ.erase i, node (v j)

theorem extra_one (i : Fin d) : extra v 1 (unitV i) = others v i := by
  rw [extra,← prod_erase_mul _ _ (mem_univ i)]
  simp only [unitV,ite_true,tsub_self,pow_zero,mul_one]
  exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1,Nat.sub_zero,pow_one]

theorem denom_next {a : V d} (ha : a ∈ cube d R) :
    denom v (R+1) a = denom v R a * nodes v := by
  simpa [nodes] using (denom_factor (l := 1) v a (fun i => (cube_iff.mp ha i).le)).symm

theorem derivative_denom {a : V d} (ha : a ∈ cube d R) :
    nodes v * derivative (denom v R a) =
    ∑ i, ((R : (ZMod p)[X]) - ↑(a i)) * denom v R a * others v i := by
  unfold denom
  rw [derivative_prod_finset,mul_sum]
  apply sum_congr rfl
  intro i _
  have he : nodes v = others v i * node (v i) := (prod_erase_mul _ _ (mem_univ i)).symm
  have hi := cube_iff.mp ha i
  have hd : node (v i) * derivative (node (v i)^(R-a i)) =
      ((R : (ZMod p)[X])-↑(a i)) * node (v i)^(R-a i) := by
    rw [derivative_pow, map_natCast, ← Nat.cast_sub hi.le,
      show derivative (node (v i)) = 1 by simp [node],mul_one]
    calc
      _ = (↑(R-a i : ℕ) : (ZMod p)[X]) * node (v i)^((R-a i-1)+1) := by rw [pow_succ]; ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ R-a i)]
  rw [he,← prod_erase_mul univ (fun j => node (v j)^(R-a j)) (mem_univ i)]
  linear_combination others v i * (∏ j ∈ univ.erase i, node (v j)^(R-a j)) * hd

theorem derivative_nodes : derivative (nodes v) = ∑ i, others v i := by
  simp [nodes,derivative_prod_finset,node,others]


theorem op_test (hf : short R f) :
    test (R+1) v (op s f) = nodes v * derivative (test R v f) +
      ((s : (ZMod p)[X])-↑R)*derivative (nodes v)*test R v f := by
  let g : Arr p d := fun a => derivative (f a)
  have hg : short R g := by intro a ha; simp [g,hf a ha]
  have hg' : test (R+1) v g = test R v g * nodes v := by
    have hh := move_test (h := 1) (b := 0) v hg (fun _ => Nat.zero_le _)
    have hz : move (0 : V d) g = g := by funext a; simp [move,show a - (0 : V d) = a by funext i; simp]
    simpa [hz,extra,nodes] using hh
  have hu (i : Fin d) : test (R+1) v (up s i f) =
      (∑ a ∈ cube d R, ((s : (ZMod p)[X])-↑(a i))*f a * denom v R a) * others v i := by
    unfold up
    rw [move_test v (R := R), extra_one]
    · rfl
    · intro a ha; simp [hf a ha]
    · intro j; unfold unitV; split <;> decide
  have hop : test (R+1) v (op s f) =
      test (R+1) v g + ∑ i, test (R+1) v (up s i f) := by
    simp only [test,op,g,add_mul,Finset.sum_mul,sum_add_distrib]
    rw [Finset.sum_comm (s := cube d (R+1)) (t := univ)]
  rw [hop,hg']
  simp only [hu,Finset.sum_mul]
  rw [Finset.sum_comm (s := univ) (t := cube d R)]
  simp only [test,derivative_sum,mul_sum,Finset.sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [derivative_mul,mul_add,← mul_assoc (nodes v) (f a),mul_comm (nodes v) (f a),
      mul_assoc (f a),derivative_denom v ha,derivative_nodes]
  simp only [g,mul_sum,Finset.sum_mul]
  rw [show derivative (f a) * denom v R a * nodes v = nodes v * (derivative (f a) * denom v R a)
    by ring,add_assoc,add_right_inj,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem op_grid {B : Finset (ZMod p)} (hf : short R f) (hz : vanishes B R f) :
    vanishes B (R+1) (op s f) := by
  intro v hv
  rw [op_test v hf,hz v hv,map_zero,mul_zero,mul_zero,add_zero]

end
end Paley.Raise

import PaleyManyLift

/-! Convert v-monomials to (T+v)-monomials only after the degree tests. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

def changePoly (p n : ℕ) [Fact p.Prime] : (ZMod p)[X][X] := (X-C X)^n

def changeCoeff (p : ℕ) [Fact p.Prime] (i b : Tail d e) : (ZMod p)[X] :=
  ∏ j, (changePoly p (i j).val).coeff (b j).val

theorem change_expansion (i : Tail d e) (v : Fin d → ZMod p) :
    mon (coords i) v = ∑ b : Tail d e, changeCoeff p i b * term p b v := by
  have he (j : Fin d) : C (v j ^ (i j).val) =
      ∑ k : Fin e, (changePoly p (i j).val).coeff k.val * node (v j)^k.val := by
    have hd : (changePoly p (i j).val).natDegree < e := by
      rw [changePoly,natDegree_pow,natDegree_X_sub_C,mul_one]; exact (i j).isLt
    have he := eval_eq_sum_range' (x := node (v j)) hd
    rw [← Fin.sum_univ_eq_sum_range] at he
    rw [← he]
    simp only [changePoly,eval_pow,eval_sub,eval_X,eval_C,node,map_neg,map_pow]
    rw [show X - -C (v j) - X = C (v j) by ring]
  rw [mon,map_prod]
  simp only [coords,he]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun b _ => by rw [prod_mul_distrib]; rfl

theorem box_image (q : Tail d e → (ZMod p)[X]) : boxSum q ∈ images p d e := by
  have he : boxSum q = ∑ i, q i • ∑ b, changeCoeff p i b • term p b := by
    funext v
    simp only [boxSum,change_expansion,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,rfl⟩))

def convertData (w : Idx d J e → (ZMod p)[X]) : Data p d e J :=
  fun l => ∑ u, if l.1 = u.val.1 then w u * changeCoeff p u.val.2 l.2 else 0

theorem convert_value (w : Idx d J e → (ZMod p)[X]) (v : Fin d → ZMod p) :
    cleared t (convertData w) v = shortValue t w v := by
  rw [cleared,shortValue]
  simp only [convertData,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem u.val.1 (mem_univ _)]
  · simp only [ite_true,basic,generator,change_expansion,Finset.sum_mul,mul_sum]
    exact sum_congr rfl fun b _ => by ring
  intro i _ hi
  simp [hi]

end
end Paley.Raise

import PaleyManyShort

/-! Interpolation in arbitrary dimension. Keep the label monomials
independent of T throughout the degree tests. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

variable {A B : Finset (ZMod p)} {bad : ZMod p → Finset (ZMod p)}

def boxSum (q : Tail d e → (ZMod p)[X]) (v : Fin d → ZMod p) :=
  ∑ i, q i * mon (coords i) v

def tensor {E : Finset (ZMod p)} (s : Nodes B E e) (i : Tail d e) :
    ((Fin d → s.live) → ZMod p) →ₗ[ZMod p] ZMod p :=
  ∑ y : Fin d → s.live, (∏ k, (s.basis (y k)).coeff (i k).val) • LinearMap.proj y

theorem tensor_eval {E : Finset (ZMod p)} (s : Nodes B E e)
    (v : Fin d → ZMod p) (x : (Fin d → s.live) → ZMod p) :
    (∑ i : Tail d e, (∏ j, v j ^ (i j).val) * tensor s i x) = s.row v x := by
  simp only [tensor,Nodes.row,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have he (i : Fin d) : (s.basis (y i)).eval (v i) =
      ∑ j : Fin e, (s.basis (y i)).coeff j.val * (v i)^j.val := by
    rw [eval_eq_sum_range' (s.degree (y i)),← Fin.sum_univ_eq_sum_range]
  simp_rw [he]
  rw [Fintype.prod_sum,Finset.sum_mul]
  exact sum_congr rfl fun i _ => by rw [prod_mul_distrib]; ring

variable (s : ∀ a : A, Nodes B (bad a) e)

def coord (i : Tail d e) : Paley.Data A d J s →ₗ[ZMod p] (ZMod p)[X] :=
  flipT.comp ((Paley.assemble A J).comp (LinearMap.pi fun a => LinearMap.pi fun j =>
    ({ toFun := fun x => tensor (s a) i (x a j)
       map_add' := by intros; simp
       map_smul' := by intros; simp } : Paley.Data A d J s →ₗ[ZMod p] ZMod p)))

theorem coord_degree (x : Paley.Data A d J s) (i : Tail d e) :
    (coord s i x).degree < ↑(A.card*J) :=
  flipT_degree (mem_degreeLT.mp ((jetEquiv A J).symm
    (fun a j => tensor (s a) i (x a j))).property)

theorem coord_value (x : Paley.Data A d J s) (v : Fin d → ZMod p) :
    flipT (boxSum (fun i => coord s i x) v) = slicePoly s v x := by
  let y := fun i : Tail d e => fun (a : A) (j : Fin J) => tensor (s a) i (x a j)
  let z := fun (a : A) (j : Fin J) => (s a).row v (x a j)
  have hz : (∑ i : Tail d e, (∏ k, v k^(i k).val) • y i) = z := by
    funext a j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact tensor_eval (s a) v (x a j)
  change flipT (∑ i : Tail d e, flipT (Paley.assemble A J (y i)) *
    C (∏ k, v k^(i k).val)) = Paley.assemble A J z
  rw [← hz]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,← smul_eq_C_mul,map_smul,flipT_twice]

theorem coord_vanish (x : Paley.Data A d J s) {a : A} {v : Fin d → ZMod p}
    {i : Fin d} (hi : v i ∈ bad a.val) :
    (X-C a.val)^J ∣ boxSum (fun k => coord s k x) v := by
  obtain ⟨g,hg⟩ := slice_vanish s x hi
  have ht := congrArg flipT ((coord_value s x v).trans hg)
  rw [flipT_twice] at ht
  change _ = (((X-C (-a.val))^J)*g).comp (-X) at ht
  rw [mul_comp,pow_comp,sub_comp,X_comp,C_comp,map_neg,show -X - -C a.val = -(X-C a.val)
    by ring,neg_eq_neg_one_mul,mul_pow] at ht
  rw [ht]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

end
end Paley.Raise

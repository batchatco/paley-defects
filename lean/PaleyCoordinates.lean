import PaleyShort

/-! Polynomial coordinates for the Lagrange data of Section 3. -/
namespace Paley
open Polynomial Finset
variable {K : Type*} [Field K] {J e : ℕ}

noncomputable def flipT : K[X] →ₗ[K] K[X] where
  toFun f := f.comp (-X)
  map_add' _ _ := add_comp
  map_smul' _ _ := smul_comp _ _ _

theorem flipT_twice (f : K[X]) : flipT (flipT f) = f := by
  change (f.comp (-X)).comp (-X) = f
  rw [comp_assoc,neg_comp,X_comp,neg_neg,comp_X]

theorem flipT_degree {f : K[X]} {D : ℕ} (h : f.degree < ↑D) :
    (flipT f).degree < ↑D := by
  by_cases hf : f = 0
  · simp [hf]
  have hn : flipT f ≠ 0 := fun he => hf (by rw [← flipT_twice f,he,map_zero])
  apply (natDegree_lt_iff_degree_lt hn).mp
  change (f.comp (-X)).natDegree < D
  rw [natDegree_comp,natDegree_neg,natDegree_X,mul_one]
  exact (natDegree_lt_iff_degree_lt hf).mpr h

/-- Positive centers for the CRT lift. -/
noncomputable def liftAt (A : Finset K) (J : ℕ) : (A → K[X]) →ₗ[K] K[X] :=
  flipT.comp ((interpolate A J).comp (LinearMap.pi fun a => flipT.comp (LinearMap.proj a)))

theorem liftAt_degree (A : Finset K) (J : ℕ) (f : A → K[X]) :
    (liftAt A J f).degree < ↑(A.card*J) :=
  flipT_degree (interpolate_degree A J (fun a => flipT (f a)))

theorem liftAt_spec (A : Finset K) (J : ℕ) (f : A → K[X]) (a : A) :
    (X-C a.val)^J ∣ liftAt A J f - f a := by
  obtain ⟨g,hg⟩ := interpolate_spec A J (fun b => flipT (f b)) a
  have h := congrArg flipT hg
  rw [map_sub,flipT_twice] at h
  change liftAt A J f - f a = (((X-C (-a.val))^J)*g).comp (-X) at h
  rw [h,mul_comp,pow_comp,sub_comp,X_comp,C_comp,map_neg,
    show -X - -C a.val = -(X-C a.val) by ring,neg_eq_neg_one_mul,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

section Tensor
variable [DecidableEq K] {B E : Finset K}

noncomputable def Nodes.tensor (s : Nodes B E e) (i k : Fin e) :
    ((Fin 2 → s.live) → K) →ₗ[K] K :=
  ∑ y : Fin 2 → s.live, ((s.basis (y 0)).coeff i * (s.basis (y 1)).coeff k) •
    LinearMap.proj y

theorem Nodes.expand (s : Nodes B E e) (v : Fin 2 → K) (x : (Fin 2 → s.live) → K) :
    (∑ i : Fin e, ∑ k : Fin e, (v 0^i.val * v 1^k.val) * s.tensor i k x) =
      s.row v x := by
  simp only [tensor,row,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,Fin.prod_univ_two,mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [eval_eq_sum_range' (s.degree (y 0)),eval_eq_sum_range' (s.degree (y 1)),
    ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun k _ => by ring
end Tensor

section Prime
variable {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {bad : ZMod p → Finset (ZMod p)}

noncomputable def assemble (A : Finset K) (J : ℕ) : (A → Fin J → K) →ₗ[K] K[X] :=
  (degreeLT K (A.card*J)).subtype.comp (jetEquiv A J).symm.toLinearMap

noncomputable def coordinates (s : ∀ a : A, Nodes B (bad a) e) (i k : Fin e) :
    Data A 2 J s →ₗ[ZMod p] (ZMod p)[X] :=
  flipT.comp ((assemble A J).comp (LinearMap.pi fun a => LinearMap.pi fun j =>
    ({ toFun := fun x => (s a).tensor i k (x a j)
       map_add' := by intros; simp
       map_smul' := by intros; simp } : Data A 2 J s →ₗ[ZMod p] ZMod p)))

theorem coordinates_degree (s : ∀ a : A, Nodes B (bad a) e)
    (x : Data A 2 J s) (i k : Fin e) :
    (coordinates s i k x).degree < ↑(A.card*J) :=
  flipT_degree (mem_degreeLT.mp ((jetEquiv A J).symm
    (fun a j => (s a).tensor i k (x a j))).property)

theorem coordinates_value (s : ∀ a : A, Nodes B (bad a) e)
    (x : Data A 2 J s) (v : Fin 2 → ZMod p) :
    (boxValue (fun i k => coordinates s i k x) v).comp (-X) = slicePoly s v x := by
  let y := fun i k => fun (a : A) (j : Fin J) => (s a).tensor i k (x a j)
  let z := fun (a : A) (j : Fin J) => (s a).row v (x a j)
  have hz : (∑ i : Fin e, ∑ k : Fin e, (v 0^i.val * v 1^k.val) • y i k) = z := by
    funext a j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact (s a).expand v (x a j)
  change flipT (∑ i : Fin e, ∑ k : Fin e, flipT (assemble A J (y i k)) *
    C (v 0^i.val * v 1^k.val)) = assemble A J z
  rw [← hz]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [mul_comm,← smul_eq_C_mul,map_smul,flipT_twice]
end Prime
end Paley

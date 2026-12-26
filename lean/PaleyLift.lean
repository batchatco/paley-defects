import PaleyCoordinates

/-! Apply the short-list reduction coefficientwise to linear families.
The multipliers can be chosen separately at each row before CRT lifting. -/
namespace Paley.Short
open Polynomial Finset
variable {p J e t : ℕ} [Fact p.Prime]
variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

theorem expand (ht : 0 < t) (hp : J ≤ p)
    (q : Fin e → Fin e → V →ₗ[ZMod p] (ZMod p)[X])
    (z : Fin J → (ZMod p)[X]) :
    ∃ f : Idx J e → V →ₗ[ZMod p] (ZMod p)[X], ∀ x v,
      ∑ u, f u x * basic t u v =
        boxValue (fun i k => q i k x) v * ∑ j, z j * weight t J j v := by
  have h (l : Full J e) : ∃ a : Idx J e → (ZMod p)[X],
      ∑ u, a u • basic t u = gen t J l.1 l.2.1 l.2.2 :=
    (Submodule.mem_span_range_iff_exists_fun (ZMod p)[X]).mp
      (in_span ht hp l.1.isLt l.2.1.isLt l.2.2.isLt)
  choose a ha using h
  refine ⟨fun u => ∑ l : Full J e, (LinearMap.mulLeft (ZMod p) (z l.1 * a l u)).comp
    (q l.2.1 l.2.2),?_⟩
  intro x v
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,sum_mul]
  rw [sum_comm, mul_sum]
  have hs (l : Full J e) :
      (∑ u, z l.1 * a l u * q l.2.1 l.2.2 x * basic t u v) =
      q l.2.1 l.2.2 x * C (v 0^l.2.1.val * v 1^l.2.2.val) *
        (z l.1 * weight t J l.1 v) := by
    have he := congrFun (ha l) v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,gen] at he
    rw [Rec.weight_formula]
    calc
      _ = (z l.1 * q l.2.1 l.2.2 x) * ∑ u, a l u * basic t u v := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [he]; ring
  simp_rw [hs]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,boxValue,sum_mul]
  exact sum_congr rfl fun i _ => by rw [sum_mul]

/-- Extend the coefficient array by zero back to the original box. -/
noncomputable def pad (f : Idx J e → (ZMod p)[X]) (j : Fin J) : Box p e :=
  fun i k => if h : ¬ interior (j,i,k) then f ⟨(j,i,k),h⟩ else 0

theorem pad_sum (f : Idx J e → (ZMod p)[X]) (v : Labels p) :
    (∑ j, boxValue (pad f j) v * weight t J j v) =
      ∑ u, f u * basic t u v := by
  let F : Full J e → (ZMod p)[X] := fun l =>
    pad f l.1 l.2.1 l.2.2 * C (v 0^l.2.1.val * v 1^l.2.2.val) * weight t J l.1 v
  have hfull : (∑ j, boxValue (pad f j) v * weight t J j v) = ∑ l, F l := by
    simp only [Fintype.sum_prod_type,F,boxValue,sum_mul]
  rw [hfull,← Fintype.sum_subtype_add_sum_subtype interior F]
  have hz : (∑ u : {l : Full J e // interior l}, F u.val) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    dsimp only [F,pad]
    rw [dite_eq_right (not_not.mpr u.property),zero_mul,zero_mul]
  rw [hz,zero_add]
  apply sum_congr rfl
  intro u _
  dsimp only [F,pad,basic,gen]
  rw [dite_eq_left u.property,Rec.weight_formula,mul_assoc]

/-- Produce a single set of polynomial coefficients with the prescribed
local reductions at every a. -/
theorem lift (A : Finset (ZMod p)) (ht : 0 < t) (hp : J ≤ p)
    (q : Fin e → Fin e → V →ₗ[ZMod p] (ZMod p)[X]) (c : ZMod p → (ZMod p)ˣ) :
    ∃ w : Idx J e → V →ₗ[ZMod p] (ZMod p)[X],
      (∀ u x, (w u x).degree < ↑(A.card*J)) ∧
      ∀ x, ∀ a ∈ A, ∀ v : Labels p,
        (X-C a)^J ∣ (∑ j, boxValue (pad (fun u => w u x) j) v * weight t J j v) -
        boxValue (fun i k => q i k x) v * (C (↑(c a) : ZMod p)^(2*t) *
          ∑ j : Fin J, (X-C a)^j.val * weight t J j v) := by
  let z := fun (a : A) (j : Fin J) =>
    C (↑(c a) : ZMod p)^(2*t) * (X-C a.val)^j.val
  choose f hf using fun a : A => expand ht hp q (z a)
  let w := fun u => (liftAt A J).comp (LinearMap.pi fun a => f a u)
  refine ⟨w, fun u x => liftAt_degree A J (fun a => f a u x),?_⟩
  intro x a ha v
  let a' : A := ⟨a,ha⟩
  have h := hf a' x v
  simp only [z,a',mul_assoc,← mul_sum] at h
  rw [pad_sum,← h,← sum_sub_distrib]
  apply dvd_sum
  intro u _
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (liftAt_spec A J (fun b => f b u x) a') _
end Paley.Short

import PaleyManyCoordinates

/-! Linear reduction onto the short list and CRT lifting at every row. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

variable {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

def shortValue (t : ℕ) (w : Idx d J e → (ZMod p)[X]) (v : Fin d → ZMod p) :=
  ∑ u, w u * basic p t u v

theorem expand (ht : 0 < t) (hp : J ≤ p)
    (q : Tail d e → W →ₗ[ZMod p] (ZMod p)[X])
    (z : Fin J → (ZMod p)[X]) :
    ∃ f : Idx d J e → W →ₗ[ZMod p] (ZMod p)[X], ∀ x v,
      shortValue t (fun u => f u x) v =
        boxSum (fun i => q i x) v * ∑ j, z j * weight t J j.val v := by
  have h (l : Full d J e) : ∃ a : Idx d J e → (ZMod p)[X],
      ∑ u, a u • basic p t u = generator p t J l.1.val (coords l.2) :=
    (Submodule.mem_span_range_iff_exists_fun (ZMod p)[X]).mp
      (short_span ht hp l.1.isLt _ (fun i => (l.2 i).isLt))
  choose a ha using h
  refine ⟨fun u => ∑ l : Full d J e, (LinearMap.mulLeft (ZMod p) (z l.1 * a l u)).comp
    (q l.2),?_⟩
  intro x v
  simp only [shortValue,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    Finset.sum_mul]
  rw [sum_comm,mul_sum]
  have hs (l : Full d J e) :
      (∑ u, z l.1 * a l u * q l.2 x * basic p t u v) =
      q l.2 x * mon (coords l.2) v * (z l.1 * weight t J l.1.val v) := by
    have he := congrFun (ha l) v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,generator] at he
    calc
      _ = (z l.1 * q l.2 x) * ∑ u, a l u * basic p t u v := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [he]; ring
  simp_rw [hs]
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => by rw [boxSum,Finset.sum_mul]

theorem lift (A : Finset (ZMod p)) (ht : 0 < t) (hp : J ≤ p)
    (q : Tail d e → W →ₗ[ZMod p] (ZMod p)[X]) (c : ZMod p → (ZMod p)ˣ) :
    ∃ w : Idx d J e → W →ₗ[ZMod p] (ZMod p)[X],
      (∀ u x, (w u x).degree < ↑(A.card*J)) ∧
      ∀ x, ∀ a ∈ A, ∀ v : Fin d → ZMod p,
        (X-C a)^J ∣ shortValue t (fun u => w u x) v -
        boxSum (fun i => q i x) v * (C (↑(c a) : ZMod p)^(d*t) *
          ∑ j : Fin J, (X-C a)^j.val * weight t J j.val v) := by
  let z := fun (a : A) (j : Fin J) =>
    C (↑(c a) : ZMod p)^(d*t) * (X-C a.val)^j.val
  choose f hf using fun a : A => expand ht hp q (z a)
  let w := fun u => (liftAt A J).comp (LinearMap.pi fun a => f a u)
  refine ⟨w, fun u x => liftAt_degree A J (fun a => f a u x),?_⟩
  intro x a ha v
  let a' : A := ⟨a,ha⟩
  have h := hf a' x v
  simp only [z,a',mul_assoc,← mul_sum] at h
  rw [← h,shortValue,shortValue,← sum_sub_distrib]
  apply dvd_sum
  intro u _
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (liftAt_spec A J (fun b => f b u x) a') _

end
end Paley.Raise

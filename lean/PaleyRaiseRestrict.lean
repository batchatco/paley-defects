import PaleyRaiseLead

/-! Map polynomial witnesses into the coefficient kernel used by the descent. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

variable {B : Finset (ZMod p)} {f : Arr p d}

theorem cube_cover {x : V d} (hx : x ∈ cube d R) :
    ∃ i : Tail d R, coords i = x :=
  ⟨fun j => ⟨x j, cube_iff.mp hx j⟩, rfl⟩

theorem test_eq (f : Arr p d) (v : Fin d → ZMod p) (R : ℕ) :
    test R v f = ∑ i : Tail d R, f (coords i) * denom v R (coords i) := by
  symm
  exact sum_of_injOn coords coords_inj.injOn
    (fun i _ => cube_iff.mpr (fun j => (i j).isLt))
    (fun x hx hn => by obtain ⟨i,rfl⟩ := cube_cover hx; exact (hn ⟨i,mem_univ _,rfl⟩).elim)
    (fun _ _ => rfl)

theorem tensor_sum (a : Tail d R) (g : Fin d → (ZMod p)[X])
    (hg : ∀ i, (g i).natDegree < E) :
    (∏ i, coeffAt s (g i) (coords a i)) =
    ∑ e : Tail d E, (∏ i, (g i).coeff (e i).val) * (bin p s a * powers p e a) := by
  have he (i : Fin d) : coeffAt s (g i) (coords a i) =
      ∑ j : Fin E, (g i).coeff j.val *
        (↑(s.choose (a i).val) * (((a i).val : ZMod p)^j.val)) := by
    rw [coeffAt,eval_eq_sum_range' (hg i),← Fin.sum_univ_eq_sum_range,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold coords
    ring
  simp_rw [he]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun e _ => by rw [prod_mul_distrib,prod_mul_distrib]; rfl

theorem tensor_mem {q : ℕ} (hq : q < R) (g : Fin d → (ZMod p)[X])
    (hg : ∀ i, (g i).natDegree < E) :
    (fun i : Tail d R => if wt (coords i) = q then
      (∏ j, coeffAt s (g j) (coords i j)) else 0)
      ∈ smallSpace p s R R E (Fin d) := by
  let u (e : Tail d E) := smallAtom p s R ((⟨q,hq⟩,e) : Fin R × Tail d E)
  have he : (fun i : Tail d R => if wt (coords i) = q then
      (∏ j, coeffAt s (g j) (coords i j)) else 0) =
      ∑ e : Tail d E, (∏ j, (g j).coeff (e j).val) • u e := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,u,smallAtom,
      show size i = wt (coords i) from rfl]
    split
    · exact tensor_sum i g hg
    simp
  rw [he]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

def restrictV (R : ℕ) (f : Arr p d) (i : Tail d R) := embed p (f (coords i))

theorem restrict_mem (hf : f ∈ space p d s E R) :
    restrictV R f ∈ extend (smallSpace p s R R E (Fin d)) := by
  unfold space at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨q,hq,g,hg,rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨⟨_,tensor_mem (s := s) hq g hg⟩,?_⟩
    funext i
    simp only [restrictV,layer]
    split <;> simp
  | zero =>
    rw [show restrictV R (0 : Arr p d) = 0 by funext i; simp [restrictV]]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show restrictV R (x+y) = restrictV R x + restrictV R y by funext i; simp [restrictV]]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show restrictV R (c • x) = embed p c • restrictV R x by funext i; simp [restrictV]]
    exact Submodule.smul_mem _ _ hx

theorem restrict_solution (hf : solution B s E R f) :
    restrictV R f ∈ below (kernel B coords R (smallSpace p s R R E (Fin d))) (total coords) R := by
  refine ⟨⟨restrict_mem hf.1,?_⟩,?_⟩
  · intro v hv
    have he := hf.2 v hv
    rw [test_eq] at he
    simpa only [map_sum,map_mul,restrictV,map_zero] using congrArg (embed p) he
  intro i hi
  rw [restrictV,space_short hf.1 _ hi,map_zero]

end
end Paley.Raise

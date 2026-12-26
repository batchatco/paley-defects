import PaleyEarly
import PaleyDescent
import Mathlib.Combinatorics.Nullstellensatz

/-! The last term of (13), including the use of the smaller cutoff
A in the Wronskian estimate while index interpolation still uses b. -/
namespace Paley.Growing
open Finset Module MvPolynomial
noncomputable section

variable {σ F V : Type*} [Fintype σ] [DecidableEq σ] [Field F]
  [AddCommGroup V] [Module F V]

/-- Project onto the invisible spaces simultaneously. Only one nonzero
coefficient on the leading layer must itself be invisible. -/
theorem slice_cost {L P b A : ℕ} (i : σ) (S : Fin L → Finset F)
    (hs : ∀ l, (S l).card = A+1)
    (C : Fin L → Fin (P+1) → V →ₗ[F] MvPolynomial σ F)
    (top : ∀ v : V, v ≠ 0 → ∃ l t, C l t v ≠ 0 ∧
      (∀ j, degreeOf j (C l t v) ≤ b) ∧ (∀ a ∈ S l, onPlane i a (C l t v) = 0)) :
    finrank F V ≤ L*(P+1)*(b-A)^Fintype.card σ := by
  classical
  let U (l : Fin L) := invisible σ (S l) b
  have hfin (l) : FiniteDimensional F (U l) :=
    FiniteDimensional.span_of_finite F (Set.finite_range _)
  choose Z hz using fun l => (U l).exists_isCompl
  let f : V →ₗ[F] ((z : Fin L × Fin (P+1)) → U z.1) :=
    LinearMap.pi fun z => ((U z.1).projectionOnto (Z z.1) (hz z.1)).comp (C z.1 z.2)
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra h
    obtain ⟨l,t,hne,hd,hw⟩ := top v h
    have hmem : C l t v ∈ U l := invisible_mem i _ _ hd hw
    have he : (U l).projectionOnto (Z l) (hz l) (C l t v) = 0 := congrFun hv (l,t)
    rw [Submodule.projectionOnto_apply_of_mem_left (hz l) hmem] at he
    exact hne (congrArg Subtype.val he)
  apply (LinearMap.finrank_le_finrank_of_injective hi).trans
  rw [finrank_pi_fintype]
  have hu (z : Fin L × Fin (P+1)) (_ : z ∈ univ) :
      finrank F (U z.1) ≤ (b-A)^Fintype.card σ := by
    simpa only [hs,Nat.add_sub_add_right] using invisible_dim σ (S z.1) b
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] using
    sum_le_card_nsmul univ _ _ hu

variable {p s q b P N M r A : ℕ} [Fact p.Prime]

def labels (p : ℕ) [Fact p.Prime] (a : ZMod p) (A : ℕ) :=
  (range (A+1)).image fun i : ℕ => a - (i : ZMod p)

theorem labels_card (a : ZMod p) (hA : A < p) : (labels p a A).card = A+1 := by
  unfold labels
  rw [card_image_of_injOn,card_range]
  intro i hi j hj he
  have hij : (i : ZMod p) = ↑j := sub_right_inj.mp he
  simp only [mem_coe,mem_range] at hi hj
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hij
  exact hij

/-- A witness on a slice among 0,...,A contradicts the smaller Wronskian
threshold. Its translated polynomial can have index degree as high as b. -/
theorem early_exclusion {B : Finset (ZMod p)} {G : ℕ → Polynomial (Polynomial (ZMod p))}
    (h : Layer B s q b P N M r G) (hP : P+b < p) (ha : A ≤ b)
    (hroot : (A+1)*(P+A) < (B.card-A)*(N-A)) {j : ℕ}
    (hj : j ≤ q) (hd : q-j ≤ A) :
    (G 0).eval (j : Polynomial (ZMod p)) = 0 := by
  by_contra hn
  have hg := witness_ne h.binomial ((Nat.le_add_right s N).trans_lt h.below) G hn
  obtain ⟨hu,hc⟩ := witness_bounds (s := s) G hd
    (fun a h' => h.coeffDegree a (h'.trans ha) j hj)
  apply hroot.not_ge
  apply bivariate_multiplicity (by omega : P+A < p) B _ hg hu hc
  intro u hmem
  rw [witness_eval]
  exact h.propagated u hmem j hj

omit [DecidableEq σ] in
/-- If a slice survives, some point of the small integer grid detects it. -/
theorem box_point (f : MvPolynomial σ (ZMod p)) (hp : b < p)
    (hd : ∀ j, degreeOf j f ≤ b) (hne : f ≠ 0) :
    ∃ x : σ → ℕ, (∀ j, x j ≤ b) ∧ eval (fun j => (x j : ZMod p)) f ≠ 0 := by
  classical
  by_contra! h
  apply hne
  apply eq_zero_of_eval_zero_at_prod_finset f (fun _ => (range (b+1)).image (fun i : ℕ => (i : ZMod p)))
    (by
      intro i
      rw [card_image_of_injOn,card_range]
      · exact Nat.lt_succ_of_le (hd i)
      intro i hi j hj he
      simp only [mem_coe,mem_range] at hi hj
      simpa only [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (show i < p by omega),
        Nat.mod_eq_of_lt (show j < p by omega)] using he)
  intro y hy
  choose x hx he using fun j => mem_image.mp (hy j)
  have ht := h x (fun j => Nat.le_of_lt_succ (mem_range.mp (hx j)))
  rw [← show (fun j => (x j : ZMod p)) = y from funext he]
  exact ht
end
end Paley.Growing

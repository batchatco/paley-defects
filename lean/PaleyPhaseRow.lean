import PaleyPhaseKernel

/-! Pick a row representative by averaging norms of pairs. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]
variable {χ : MulChar (ZMod p) ℂ}

theorem pair_center {α : Type*} (B : Finset α) (hb : B.Nonempty) (f : α → ℂ) :
    ∃ b ∈ B, 2*‖∑ x ∈ B, f x‖ ≤ ∑ x ∈ B, ‖f b+f x‖ := by
  apply exists_le_of_sum_le hb
  have h := norm_sum_le B (fun b => ∑ x ∈ B, (f b+f x))
  have hh : (∑ b ∈ B, ∑ x ∈ B, (f b+f x)) =
      (B.card:ℂ)*(2*(∑ x ∈ B, f x)) := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    ring
  rw [hh,norm_mul,norm_mul,Complex.norm_natCast] at h
  apply le_trans _ (h.trans (sum_le_sum fun b _ => norm_sum_le B (fun x => f b+f x)))
  simp

def representative (x : ZMod p) := if h : x = 0 then (1 : (ZMod p)ˣ) else Units.mk0 x h

theorem pair_cost (hk : 1 ≤ k) (hχ : χ^k = 1) (x y : ZMod p) :
    (if y ≠ 0 ∧ ¬ ∃ h : χ.toUnitHom.ker, y = ↑(representative x*h.val)
     then (1:ℝ) else 0) ≤ 4*(k:ℝ)^2*(2-‖χ x+χ y‖) := by
  have hn (z : ZMod p) : ‖χ z‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [hz,χ.map_zero]
    exact (phase_power hk hχ hz).2.le
  split
  next h =>
    by_cases hx : x = 0
    · have hh := hn y
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      rw [hx,χ.map_zero,zero_add]
      exact le_trans (show (1:ℝ) ≤ 4*(k:ℝ)^2*1 by nlinarith)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h1 := phase_power hk hχ hx
    have h2 := phase_power hk hχ h.1
    apply phase_pair hk h1.2 h2.2 h1.1 h2.1
    intro hh
    apply h.2
    apply (phase_coset χ _ h.1).mpr
    simpa [representative,hx] using hh.symm
  next =>
    apply mul_nonneg (by positivity)
    linarith [norm_add_le (χ x) (χ y),hn x,hn y]


def characterGap (χ : MulChar (ZMod p) ℂ) (A B : Finset (ZMod p)) : ℝ :=
  (A.card:ℝ)*B.card - ∑ a ∈ A, ‖∑ b ∈ B, χ (a+b)‖

theorem phase_defect (hk : 1 ≤ k) (hχ : χ^k = 1)
    (A B : Finset (ZMod p)) (hb : B.Nonempty) :
    ∃ c, (defect A B χ.toUnitHom.ker c : ℝ) ≤ 8*(k:ℝ)^2*characterGap χ A B := by
  classical
  choose b _ h using fun a : ZMod p => pair_center B hb (fun x => χ (a+x))
  let c := fun a => representative (a+b a)
  refine ⟨c,?_⟩
  have hh (a : ZMod p) :
      (rowCount B χ.toUnitHom.ker c a : ℝ) ≤ 8*(k:ℝ)^2*((B.card:ℝ)-‖∑ x ∈ B, χ (a+x)‖) := by
    have he := sum_le_sum (s := B) (fun x _ => pair_cost hk hχ (a+b a) (a+x))
    rw [sum_boole,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at he
    unfold rowCount exceptions c
    refine le_trans (le_of_eq ?_) (he.trans ?_)
    · refine congrArg (fun S : Finset (ZMod p) => (S.card : ℝ)) ?_
      apply Finset.ext
      intro x
      simp only [mem_filter]
    linarith only [mul_le_mul_of_nonneg_left (h a) (sq_nonneg (k:ℝ))]
  have hh' := sum_le_sum (s := A) (fun a _ => hh a)
  unfold defect characterGap
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum] at hh'
  exact hh'

end
end Paley.Raise

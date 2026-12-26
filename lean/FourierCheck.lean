import PaleyFourierGram
open Finset Matrix ZMod
open scoped ComplexConjugate
namespace Paley.Frame
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open scoped Matrix.Norms.L2Operator
open Real

theorem entry_control {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ Fintype.card ι * c := by
  apply schur_op _ (by positivity)
  intro j
  have hb (i : ι) : ‖(Aᴴ*A) i j‖ ≤ (Fintype.card ι:ℝ)*(c*c) := by
    rw [Matrix.mul_apply]
    apply (norm_sum_le _ _).trans
    apply le_trans (sum_le_card_nsmul _ _ (c*c) ?_)
    · rw [card_univ,nsmul_eq_mul]
    intro k _
    rw [conjTranspose_apply,norm_mul,norm_star]
    exact mul_le_mul (h k i) (h k j) (norm_nonneg _) hc
  apply le_trans (sum_le_card_nsmul _ _ _ (fun i _ => hb i))
  rw [card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem fourier_compare (hp : p % 4 = 1) (Ω : Finset (Index p)) (hf : none ∉ Ω) :
    let A := restrict (fourier p true) Ω
    let B := restrict (fourier p false) Ω
    ‖Aᴴ*A-Bᴴ*B‖ ≤ 2*Ω.card/(p:ℝ) := by
  intro A B
  rw [show 2*(Ω.card:ℝ)/p = Fintype.card Ω * (2/(p:ℝ)) by rw [Fintype.card_coe];ring]
  apply entry_control _ (by positivity)
  intro i j
  unfold A B restrict
  rw [Matrix.sub_apply,conjTranspose_submatrix,conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    submatrix_apply,submatrix_apply]
  have hs (x : Ω) : ∃ a, x.val = some a := by
    cases hx : x.val with
    | none => exact False.elim (hf (hx ▸ x.property))
    | some a => exact ⟨a,rfl⟩
  obtain ⟨a,ha⟩ := hs i
  obtain ⟨b,hb⟩ := hs j
  rw [ha,hb]
  exact finite_difference hp a b

theorem weighted_frame (hp : p % 4 = 1) (hl : 10^14 ≤ p)
    (Ω : Finset (Index p)) (hne : Ω.Nonempty)
    (hΩ : Ω.card ≤ ⌊(1+1/20000)*√p⌋₊) :
    let A := restrict (fourier p false) Ω
    let σ := (toEuclideanLin A).singularValues
    ‖Aᴴ*A - 1‖ ≤ (99993/100000 : ℝ) ∧
      0 < σ (Ω.card-1) ∧ σ 0 / σ (Ω.card-1) < 170 :=
  frame_bound hp hl _ (fourier_gram hp) Ω hne hΩ

theorem equal_frame (hp : p % 4 = 1) (hl : 10^14 ≤ p)
    (Ω : Finset (Index p)) (hf : none ∉ Ω) (hne : Ω.Nonempty)
    (hΩ : Ω.card ≤ ⌊(1+1/20000)*√p⌋₊) :
    let A := restrict (fourier p true) Ω
    let σ := (toEuclideanLin A).singularValues
    ‖Aᴴ*A - 1‖ ≤ (999931/1000000 : ℝ) ∧
      0 < σ (Ω.card-1) ∧ σ 0 / σ (Ω.card-1) < 171 := by
  intro A σ
  let B := restrict (fourier p false) Ω
  have hh : 2*Ω.card/(p:ℝ) ≤ 1/1000000 := by
    have hx : 10000000 ≤ √p := by
      rw [le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast (by norm_num at hl ⊢;exact hl)
    have ht : (Ω.card:ℝ) ≤ (1+1/20000)*√p :=
      (Nat.cast_le.mpr hΩ).trans (Nat.floor_le (by positivity))
    have hp' : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    rw [div_le_iff₀ hp']
    nlinarith only [hx,ht,sq_sqrt hp'.le]
  have ha : ‖Aᴴ*A-1‖ ≤ (999931/1000000:ℝ) := by
    have he : ‖Aᴴ*A-Bᴴ*B‖ ≤ 1/1000000 := (fourier_compare hp Ω hf).trans hh
    have hb : ‖Bᴴ*B-1‖ ≤ (99993/100000:ℝ) := (weighted_frame hp hl Ω hne hΩ).1
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Bᴴ*B) _).trans
      ((add_le_add he hb).trans (by norm_num))
  have hc := card_pos.mpr hne
  have h1 : |σ (Ω.card-1)^2-1| ≤ 999931/1000000 :=
    (singular_deviation A (by rw [Fintype.card_coe];omega : Ω.card-1 < Fintype.card Ω)).trans ha
  have h2 : |σ 0^2-1| ≤ 999931/1000000 :=
    (singular_deviation A (by simpa using hc : 0 < Fintype.card Ω)).trans ha
  have h3 := (abs_le.mp h1).1
  have h4 := (abs_le.mp h2).2
  have hv : 0 < σ (Ω.card-1) := by
    have : 0 ≤ σ (Ω.card-1) := (toEuclideanLin A).singularValues_nonneg _
    nlinarith
  refine ⟨ha,hv,(div_lt_iff₀ hv).mpr ?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  linarith only [h3,h4]

end
end Paley.Frame

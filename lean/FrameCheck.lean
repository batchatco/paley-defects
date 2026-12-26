import PaleyRealization

/-! A comparison statement without project-specific definitions in its type.
The operator norm is written directly on the continuous linear map. -/
namespace PaperCheck
open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem frame_expanded (hp : p % 4 = 1) (hl : 10^14 ≤ p) :
    ∃ Φ : Matrix (Fin ((p+1)/2)) (Option (ZMod p)) ℝ,
      Φ * Φᴴ = (2 : ℝ) • 1 ∧
      (∀ i j, (Φᴴ * Φ) i j = (if i = j then (1 : ℝ) else 0) +
        (Real.sqrt p)⁻¹ * (match i,j with
          | none,none => (0 : ℝ)
          | some _,none | none,some _ => 1
          | some a,some b => (quadraticChar (ZMod p) (a-b) : ℝ))) ∧
      ∀ Ω : Finset (Option (ZMod p)), Ω.Nonempty →
        Ω.card ≤ ⌊((1 : ℝ) + 1/20000)*Real.sqrt p⌋₊ →
        let A := Φ.submatrix id (fun i : Ω => i.val)
        let T := Matrix.toEuclideanLin A
        let σ := T.singularValues
        ‖(Matrix.toEuclideanLin (Aᴴ * A - 1)).toContinuousLinearMap‖ ≤ (99993/100000 : ℝ) ∧
        0 < σ (Ω.card - 1) ∧ σ 0 / σ (Ω.card - 1) < 170 := by
  obtain ⟨Φ,hg,ht,h⟩ := Paley.Frame.paley_frame hp hl
  refine ⟨Φ,ht,?_,h⟩
  intro i j
  rw [hg]
  cases i <;> cases j <;>
    simp only [Paley.Frame.gram, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Paley.Frame.conference, Matrix.of_apply, Paley.Frame.entry,
      RCLike.ofReal_real_eq_id, id_eq, Int.cast_zero, Int.cast_one]
end PaperCheck

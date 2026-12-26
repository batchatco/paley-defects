import PaleyConference
import Mathlib.Analysis.Matrix.Spectrum

/-! Existence in the claimed dimension. Diagonalize G and use the rows
of the adjoint unitary corresponding to eigenvalue two. -/
namespace Paley.Frame
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}

theorem eigen_binary (h : G.IsHermitian) (hs : G*G = G+G) (i : ι) :
    h.eigenvalues i = 0 ∨ h.eigenvalues i = 2 := by
  have he := congrArg (Unitary.conjStarAlgAut ℝ _ (star h.eigenvectorUnitary)) hs
  rw [map_mul,map_add,h.conjStarAlgAut_star_eigenvectorUnitary] at he
  have hi := congrArg (fun M : Matrix ι ι ℝ => M i i) he
  simp only [mul_diagonal,diagonal_apply_eq,Matrix.add_apply,Function.comp_apply,
    RCLike.ofReal_real_eq_id,id_eq] at hi
  exact (mul_eq_zero.mp (show h.eigenvalues i * (h.eigenvalues i-2) = 0 by
    linarith only [hi])).imp_right sub_eq_zero.mp

theorem gram_factor (h : G.IsHermitian) (hs : G*G = G+G) {d : ℕ}
    (ht : G.trace = 2*(d : ℝ)) :
    ∃ Φ : Matrix (Fin d) ι ℝ, Φᴴ * Φ = G ∧ Φ * Φᴴ = (2 : ℝ) • 1 := by
  classical
  let I := univ.filter fun i => h.eigenvalues i = 2
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hp (j : ι) : h.eigenvalues j = if h.eigenvalues j = 2 then 2 else 0 := by
    rcases eigen_binary h hs j with h0|h2
    · simp [h0]
    · simp [h2]
  have hc : Fintype.card I = d := by
    have htr := h.trace_eq_sum_eigenvalues
    rw [ht] at htr
    simp only [RCLike.ofReal_real_eq_id,id_eq] at htr
    have he : 2*(d : ℝ) = (I.card : ℝ)*2 := by
      rw [htr]
      unfold I
      rw [← nsmul_eq_mul,← sum_const, sum_filter]
      exact sum_congr rfl fun j _ => hp j
    rw [Fintype.card_coe]
    exact_mod_cast (show (I.card : ℝ) = d by linarith)
  let e := (Fintype.equivFinOfCardEq hc).symm
  let a : Fin d → ι := fun i => (e i).val
  let Φ : Matrix (Fin d) ι ℝ := of fun k i => Real.sqrt 2 * U i (a k)
  refine ⟨Φ,?_,?_⟩
  · have spec : G = U * diagonal h.eigenvalues * Uᴴ := by
      have h' := h.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,Function.id_comp] at h'
      exact h'
    ext i j
    rw [spec, Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal,conjTranspose_apply,star_trivial,Φ,of_apply]
    have he : (∑ k, U i k * h.eigenvalues k * U j k) =
        ∑ k ∈ I, U i k * 2 * U j k := by
      unfold I
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      rw [hp k]
      split <;> simp
    rw [he,sum_subtype I (p := fun k => k ∈ I) (fun _ => Iff.rfl),← e.sum_comp]
    refine sum_congr rfl fun k _ => ?_
    change Real.sqrt 2 * U i (a k) * (Real.sqrt 2 * U j (a k)) =
      U i (a k) * 2 * U j (a k)
    linear_combination U i (a k) * U j (a k) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  · have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
    have ha : Function.Injective a := Subtype.val_injective.comp e.injective
    ext i j
    have ht' := congrArg (fun M : Matrix ι ι ℝ => M (a i) (a j)) hu
    simp only [Matrix.mul_apply,conjTranspose_apply,star_trivial,one_apply,ha.eq_iff] at ht'
    simp only [Matrix.mul_apply,conjTranspose_apply,star_trivial,Matrix.smul_apply,
      one_apply,smul_eq_mul,Φ,of_apply]
    rw [← ht',mul_sum]
    refine sum_congr rfl fun k _ => ?_
    linear_combination U k (a i) * U k (a j) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

variable {p : ℕ} [Fact p.Prime]

theorem frame_exists (hp : p % 4 = 1) :
    ∃ Φ : Matrix (Fin ((p+1)/2)) (Index p) ℝ,
      Φᴴ * Φ = gram p ℝ ∧ Φ * Φᴴ = (2 : ℝ) • 1 := by
  apply gram_factor (gram_symmetric hp) (gram_square hp)
  rw [gram_trace]
  exact_mod_cast (show p+1 = 2*((p+1)/2) by omega)

/-- A single frame in the prescribed dimension works for all supports at once. -/
theorem paley_frame (hp : p % 4 = 1) (hl : 10^14 ≤ p) :
    ∃ Φ : Matrix (Fin ((p+1)/2)) (Index p) ℝ,
      Φᴴ * Φ = gram p ℝ ∧ Φ * Φᴴ = (2 : ℝ) • 1 ∧
      ∀ Ω : Finset (Index p), Ω.Nonempty → Ω.card ≤ ⌊(1+1/20000)*Real.sqrt p⌋₊ →
        let A := restrict Φ Ω
        let σ := (toEuclideanLin A).singularValues
        ‖Aᴴ * A - 1‖ ≤ (99993/100000 : ℝ) ∧
          0 < σ (Ω.card-1) ∧ σ 0 / σ (Ω.card-1) < 170 := by
  obtain ⟨Φ,hg,ht⟩ := frame_exists hp
  exact ⟨Φ,hg,ht,frame_bound hp hl Φ hg⟩
end Paley.Frame

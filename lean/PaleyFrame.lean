import PaleySpectral
import PaleyFrameBounds

/-! Corollary 8. The L² operator norm and the extreme singular values refer to
the actual restricted matrix, with the support as column index type. -/
namespace Paley.Frame
open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {p : ℕ} [Fact p.Prime] {κ : Type*} [Fintype κ]
  {𝕜 : Type*} [RCLike 𝕜]

def conference (p : ℕ) [Fact p.Prime] (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Index p) (Index p) 𝕜 := Matrix.of fun i j => (entry i j : 𝕜)

def gram (p : ℕ) [Fact p.Prime] (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Index p) (Index p) 𝕜 :=
  1 + (↑(Real.sqrt p) : 𝕜)⁻¹ • conference p 𝕜

def block (Ω : Finset (Index p)) (𝕜 : Type*) [RCLike 𝕜] : Matrix Ω Ω 𝕜 :=
  (conference p 𝕜).submatrix Subtype.val Subtype.val

omit [Fact p.Prime] in
def restrict (Φ : Matrix κ (Index p) 𝕜) (Ω : Finset (Index p)) : Matrix κ Ω 𝕜 :=
  Φ.submatrix id Subtype.val

theorem block_mass (hp : p % 4 = 1) (Ω : Finset (Index p)) (k : Ω) :
    (∑ i, ‖((block Ω 𝕜)ᴴ * block Ω 𝕜) i k‖) = (mass Ω k : ℝ) := by
  unfold mass
  rw [Int.cast_sum, sum_subtype Ω (p := fun i => i ∈ Ω) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun i _ => ?_
  have he : ((block Ω 𝕜)ᴴ * block Ω 𝕜) i k = (column Ω k i : 𝕜) := by
    rw [Matrix.mul_apply]
    unfold column
    rw [Int.cast_sum,sum_subtype Ω (p := fun i => i ∈ Ω) (fun _ => Iff.rfl)]
    refine sum_congr rfl fun j _ => ?_
    simp only [conjTranspose_apply,block,conference,submatrix_apply,of_apply,star_intCast,
      Int.cast_mul]
    rw [entry_symm hp j.val i.val]
  rw [he,← RCLike.ofReal_intCast,RCLike.norm_ofReal,Int.cast_abs]

theorem block_norm (hp : p % 4 = 1) (hl : 10^14 ≤ p) (Ω : Finset (Index p))
    (hΩ : Ω.card ≤ ⌊(1+1/20000)*Real.sqrt p⌋₊) :
    ‖block Ω 𝕜‖ ≤ 99993/100000 * Real.sqrt p := by
  apply schur_op _ (by positivity)
  intro k
  rw [block_mass hp,mul_pow,Real.sq_sqrt (by positivity)]
  exact mass_estimate hl Ω hΩ k

theorem gram_restrict (Φ : Matrix κ (Index p) 𝕜) (hg : Φᴴ * Φ = gram p 𝕜)
    (Ω : Finset (Index p)) :
    (restrict Φ Ω)ᴴ * restrict Φ Ω - 1 = (↑(Real.sqrt p) : 𝕜)⁻¹ • block Ω 𝕜 := by
  unfold restrict
  rw [conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,hg]
  have h1 : (1 : Matrix (Index p) (Index p) 𝕜).submatrix
      (fun i : Ω => i.val) (fun i : Ω => i.val) = 1 :=
    Matrix.submatrix_one _ Subtype.val_injective
  unfold gram
  rw [submatrix_add,Pi.add_apply,Pi.add_apply,h1,add_sub_cancel_left]
  rfl

theorem gram_deviation (hp : p % 4 = 1) (hl : 10^14 ≤ p)
    (Φ : Matrix κ (Index p) 𝕜) (hg : Φᴴ * Φ = gram p 𝕜)
    (Ω : Finset (Index p)) (hΩ : Ω.card ≤ ⌊(1+1/20000)*Real.sqrt p⌋₊) :
    ‖(restrict Φ Ω)ᴴ * restrict Φ Ω - 1‖ ≤ (99993/100000 : ℝ) := by
  have hx : 0 < Real.sqrt p := Real.sqrt_pos_of_pos (by positivity)
  rw [gram_restrict Φ hg, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx]
  rw [inv_mul_le_iff₀ hx,mul_comm]
  exact block_norm hp hl Ω hΩ

variable [DecidableEq κ]

/-- The strengthened bound also guarantees strict positivity at the last index. -/
theorem frame_bound (hp : p % 4 = 1) (hl : 10^14 ≤ p)
    (Φ : Matrix κ (Index p) 𝕜) (hg : Φᴴ * Φ = gram p 𝕜)
    (Ω : Finset (Index p)) (hne : Ω.Nonempty)
    (hΩ : Ω.card ≤ ⌊(1+1/20000)*Real.sqrt p⌋₊) :
    let A := restrict Φ Ω
    let σ := (toEuclideanLin A).singularValues
    ‖Aᴴ * A - 1‖ ≤ (99993/100000 : ℝ) ∧
      0 < σ (Ω.card-1) ∧ σ 0 / σ (Ω.card-1) < 170 := by
  have h := gram_deviation hp hl Φ hg Ω hΩ
  have hc := card_pos.mpr hne
  exact ⟨h, singular_ratio _ h (by rwa [Fintype.card_coe] : 0 < Fintype.card Ω)
    (by rw [Fintype.card_coe]; omega : Ω.card-1 < Fintype.card Ω)⟩

/-- Corollary 8, equation (17). -/
theorem corollary_eight (hp : p % 4 = 1) (hl : 10^14 ≤ p)
    (Φ : Matrix κ (Index p) 𝕜) (hg : Φᴴ * Φ = gram p 𝕜)
    (Ω : Finset (Index p)) (hne : Ω.Nonempty)
    (hΩ : Ω.card ≤ ⌊(1+1/20000)*Real.sqrt p⌋₊) :
    let A := restrict Φ Ω
    let σ := (toEuclideanLin A).singularValues
    ‖Aᴴ * A - 1‖ < (39999/40001 : ℝ) ∧
      σ 0 / σ (Ω.card-1) < 200 := by
  obtain ⟨h,_,hs⟩ := frame_bound hp hl Φ hg Ω hne hΩ
  exact ⟨h.trans_lt (by norm_num),hs.trans (by norm_num)⟩
end
end Paley.Frame

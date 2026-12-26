import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-! Operator norm and singular value estimates in Euclidean space over ℝ or ℂ. -/
namespace Paley.Frame
open Matrix LinearMap Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace
variable {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [RCLike 𝕜]

theorem euclidean_mul (A : Matrix ι κ 𝕜) (B : Matrix κ ι 𝕜) :
    toEuclideanLin (A*B) = (toEuclideanLin A).comp (toEuclideanLin B) := by
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  intro j
  exact congrFun (mulVec_mulVec x.ofLp A B).symm j

omit [DecidableEq ι] in
theorem schur_sum (w : ι → ι → ℝ) (x : ι → ℝ) {M : ℝ}
    (hs : ∀ i j, w i j = w j i) (hn : ∀ i j, 0 ≤ w i j)
    (hc : ∀ j, ∑ i, w i j ≤ M) :
    ∑ i, ∑ j, w i j * x j * x i ≤ M * ∑ i, x i ^ 2 := by
  have h : ∑ i, ∑ j, w i j * x j ^ 2 ≤ M * ∑ j, x j ^ 2 := by
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro j _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
  have h' : ∑ i, ∑ j, w i j * x i ^ 2 ≤ M * ∑ j, x j ^ 2 := by
    rw [sum_comm]
    convert h using 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs i j]
  have he : ∑ i, ∑ j, 2 * (w i j * x j * x i) ≤
      ∑ i, ∑ j, (w i j * x j ^ 2 + w i j * x i ^ 2) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (hn i j) (sq_nonneg (x i-x j))]
  simp only [← mul_sum, sum_add_distrib] at he
  linarith only [h,h',he]

theorem schur_op (A : Matrix ι ι 𝕜) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ j, ∑ i, ‖(Aᴴ*A) i j‖ ≤ r^2) : ‖A‖ ≤ r := by
  let B := Aᴴ*A
  let T := toEuclideanLin A
  have hs (i j : ι) : ‖B i j‖ = ‖B j i‖ := by
    have h : Bᴴ = B := by simp [B]
    rw [← h, conjTranspose_apply, norm_star]
    rw [h]
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  change ‖T x‖ ≤ r * ‖x‖
  apply le_of_sq_le_sq _ (by positivity)
  have h : ‖T x‖^2 = ‖⟪x,toEuclideanLin B x⟫_𝕜‖ := by
    rw [show B = Aᴴ*A by rfl, euclidean_mul, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  rw [h,EuclideanSpace.inner_eq_star_dotProduct,mul_pow,EuclideanSpace.norm_sq_eq]
  change ‖∑ i, (∑ j, B i j * x j) * star (x i)‖ ≤ _
  simp only [sum_mul]
  apply le_trans _ (schur_sum (fun i j => ‖B i j‖) (fun i => ‖x i‖) hs
    (fun _ _ => norm_nonneg _) hc)
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_star,le_refl]

theorem singular_deviation (A : Matrix κ ι 𝕜) {i : ℕ} (hi : i < Fintype.card ι) :
    |(toEuclideanLin A).singularValues i ^ 2 - 1| ≤ ‖Aᴴ*A - 1‖ := by
  let T := toEuclideanLin A
  obtain ⟨v,hv⟩ := (T.hasEigenvalue_adjoint_comp_self_sq_singularValues
    (by rwa [finrank_euclideanSpace] : i < Module.finrank 𝕜 (EuclideanSpace 𝕜 ι))).exists_hasEigenvector
  have h1 : toEuclideanLin (1 : Matrix ι ι 𝕜) v = v := by
    apply PiLp.ext
    intro j
    exact congrFun (one_mulVec v.ofLp) j
  have h2 : toEuclideanLin (Aᴴ*A-1) v = ((↑(T.singularValues i) : 𝕜)^2-1) • v := by
    rw [map_sub,LinearMap.sub_apply,h1,euclidean_mul,toEuclideanLin_conjTranspose_eq_adjoint,
      sub_smul,one_smul]
    exact congrArg (fun w => w-v) hv.apply_eq_smul
  have ht : ‖toEuclideanLin (Aᴴ*A-1) v‖ ≤ ‖Aᴴ*A-1‖ * ‖v‖ :=
    l2_opNorm_mulVec _ _
  rw [h2,norm_smul,← RCLike.ofReal_pow,← RCLike.ofReal_one,← RCLike.ofReal_sub,
    RCLike.norm_ofReal] at ht
  exact le_of_mul_le_mul_right ht (norm_pos_iff.mpr hv.2)

theorem singular_ratio (A : Matrix κ ι 𝕜) (h : ‖Aᴴ*A-1‖ ≤ (99993/100000 : ℝ))
    {i j : ℕ} (hi : i < Fintype.card ι) (hj : j < Fintype.card ι) :
    0 < (toEuclideanLin A).singularValues j ∧
    (toEuclideanLin A).singularValues i / (toEuclideanLin A).singularValues j < 170 := by
  have hl := (abs_le.mp ((singular_deviation A hj).trans h)).1
  have hu := (abs_le.mp ((singular_deviation A hi).trans h)).2
  have hp : 0 < (toEuclideanLin A).singularValues j := by
    nlinarith [(toEuclideanLin A).singularValues_nonneg j]
  refine ⟨hp,(div_lt_iff₀ hp).mpr ?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  linarith only [hl,hu]
end Paley.Frame

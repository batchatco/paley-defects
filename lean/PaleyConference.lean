import PaleyFrame

/-! Orthogonality of the conference matrix, including the row at infinity. -/
namespace Paley.Frame
open Matrix Finset
variable {p : ℕ} [Fact p.Prime]

theorem translate_sum (hp : p % 4 = 1) (a : ZMod p) :
    ∑ x, quadraticChar (ZMod p) (x-a) = 0 := by
  have h : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  exact ((Equiv.subRight a).sum_comp (quadraticChar (ZMod p))).trans
    (quadraticChar_sum_zero h)

/-- The value at x = b completes the fractional linear map to a permutation.
The corresponding product of characters loses exactly one there. -/
theorem correlation (hp : p % 4 = 1) (a b : ZMod p) :
    ∑ x, quadraticChar (ZMod p) (x-a) * quadraticChar (ZMod p) (x-b) =
      (if a = b then (p : ℤ) else 0) - 1 := by
  let χ := quadraticChar (ZMod p)
  by_cases hab : a = b
  · subst b
    have h (x : ZMod p) :
        χ (x-a) * χ (x-a) = 1 - (if x = a then 1 else 0 : ℤ) := by
      by_cases hx : x = a
      · simp [hx,χ]
      rw [← sq,quadraticChar_sq_one (sub_ne_zero.mpr hx),ite_eq_right hx,sub_zero]
    simp only [ite_true,eq_self]
    simp_rw [show quadraticChar (ZMod p) = χ from rfl,h]
    simp [sum_sub_distrib,ZMod.card]
  let f := fun x : ZMod p => 1+(b-a)*(x-b)⁻¹
  have inj : Function.Injective f := by
    intro x y h
    exact sub_left_inj.mp (inv_injective (mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hab))
      (add_left_cancel h)))
  have hs : ∑ x, χ (f x) = 0 :=
    ((Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)).sum_comp χ).trans
      (quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega))
  have h (x : ZMod p) : χ (x-a) * χ (x-b) = χ (f x) - (if x = b then 1 else 0 : ℤ) := by
    by_cases hx : x = b
    · simp [hx,f,χ]
    have he : f x * (x-b) = x-a := by
      unfold f
      rw [add_mul,mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hx)]
      ring
    rw [ite_eq_right hx,sub_zero,← he,map_mul,mul_assoc,← sq,
      quadraticChar_sq_one (sub_ne_zero.mpr hx),mul_one]
  change ∑ x, χ (x-a)*χ (x-b) = _
  simp_rw [h]
  simp [sum_sub_distrib,hs,hab]

theorem conference_orthogonal (hp : p % 4 = 1) (i j : Index p) :
    ∑ k : Index p, entry k i * entry k j = if i = j then (p : ℤ) else 0 := by
  rw [Fintype.sum_option]
  cases i <;> cases j <;> simp only [entry, translate_sum hp,correlation hp,one_mul,mul_one] <;> simp [ZMod.card]

theorem conference_square (hp : p % 4 = 1) :
    conference p ℝ * conference p ℝ = (p : ℝ) • (1 : Matrix (Index p) (Index p) ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply,one_apply,smul_eq_mul]
  simp only [conference,of_apply]
  have h := congrArg (Int.cast (R := ℝ)) (conference_orthogonal hp i j)
  push_cast at h
  rw [← show (∑ k, (entry k i : ℝ)*entry k j) =
        ∑ k, (entry i k : ℝ)*entry k j from
        sum_congr rfl fun k _ => by rw [entry_symm hp k i],h]
  split <;> simp

theorem gram_symmetric (hp : p % 4 = 1) : (gram p ℝ).IsHermitian := by
  have he : (conference p ℝ)ᴴ = conference p ℝ := by
    ext i j
    simp [conference,entry_symm hp j i]
  unfold IsHermitian gram
  rw [conjTranspose_add,conjTranspose_one,conjTranspose_smul,he,star_trivial]

theorem gram_square (hp : p % 4 = 1) : gram p ℝ * gram p ℝ = gram p ℝ + gram p ℝ := by
  let D := (↑(Real.sqrt p) : ℝ)⁻¹ • conference p ℝ
  have hd : D*D = 1 := by
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    unfold D
    rw [Matrix.smul_mul,Matrix.mul_smul,conference_square hp,smul_smul,smul_smul,
      ← sq,inv_pow,Real.sq_sqrt (by positivity),
      inv_mul_cancel₀ hp',one_smul]
  change (1+D)*(1+D) = 1+D+(1+D)
  rw [add_mul,Matrix.one_mul,mul_add,hd,Matrix.mul_one]
  abel

theorem gram_trace (p : ℕ) [Fact p.Prime] : (gram p ℝ).trace = (p : ℝ)+1 := by
  have he (i : Index p) : gram p ℝ i i = 1 := by
    cases i <;> simp [gram,conference,entry]
  simp [Matrix.trace,he,Index,ZMod.card]
end Paley.Frame

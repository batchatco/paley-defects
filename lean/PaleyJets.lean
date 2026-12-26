import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Extracted from FpPolySparsity.Inverse.Local.{Wronskian,Jets} in the author's
fp-poly-sparsity release. Only the polynomial Wronskian argument is needed here. -/
namespace Paley.Jets
open Polynomial Matrix Finset
variable {K I : Type*} [Field K]
/-- The square jet block in the specified column order. -/
noncomputable def block (P : ℕ → I → K[X]) {n : ℕ} (f : Fin n → I) :
    Matrix (Fin n) (Fin n) K[X] := Matrix.of fun i j => P i.val (f j)

theorem degree_block_le {n D : ℕ} (P : ℕ → I → K[X]) (f : Fin n → I)
    (h : ∀ i < n, ∀ j, (P i j).natDegree ≤ D) :
    (block P f).det.natDegree ≤ n * D := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hprod : (∏ i, block P f (σ i) i).natDegree ≤ n * D := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, D := sum_le_sum fun i _ => h _ (σ i).isLt (f i)
      _ = _ := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    simpa [hσ] using hprod

/-- First `n` jets span the last column through jet `n` under a singularity. -/
theorem cramer_extra_row {n : ℕ} (P : ℕ → I → K[X]) (f : Fin (n + 1) → I)
    (hfull : (block P f).det = 0)
    (hd : (block P (fun j : Fin n => f j.succ)).det ≠ 0) :
    let A := block P (fun j : Fin n => f j.succ)
    let b := fun i : Fin n => P i.val (f 0)
    ∀ t ≤ n, (∑ j : Fin n, P t (f j.succ) * A.cramer b j) = P t (f 0) * A.det := by
  let A := block P (fun j : Fin n => f j.succ)
  let b := fun i : Fin n => P i.val (f 0)
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hfull
  let v := fun j : Fin n => w j.succ
  have hall (t : ℕ) (ht : t ≤ n) :
      (∑ j : Fin n, P t (f j.succ) * v j) = P t (f 0) * (-w 0) := by
    have hrow := congrFun hw0 (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (n + 1))
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_succ, block,
      Matrix.of_apply] at hrow
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_right hrow
  have hAv : A *ᵥ v = (-w 0) • b := by
    ext i : 1
    rw [Pi.smul_apply, smul_eq_mul, mul_comm (-w 0)]
    exact hall i.val i.isLt.le
  have hfirst : -w 0 ≠ 0 := by
    intro h
    rw [h, zero_smul] at hAv
    have := Matrix.eq_zero_of_mulVec_eq_zero hd hAv
    apply hw
    funext j
    refine Fin.cases ?_ (fun i => congrFun this i) j
    exact neg_eq_zero.mp h
  have hvc : A.det • v = (-w 0) • A.cramer b := by
    have hh : A *ᵥ (A.det • v - (-w 0) • A.cramer b) = 0 := by
      rw [mulVec_sub, mulVec_smul, mulVec_smul, hAv, mulVec_cramer, smul_comm, sub_self]
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hd hh)
  change ∀ t ≤ n, (∑ j : Fin n, P t (f j.succ) * A.cramer b j) = P t (f 0) * A.det
  intro t ht
  apply mul_left_cancel₀ hfirst
  calc
    _ = ∑ j : Fin n, P t (f j.succ) * ((-w 0) • A.cramer b) j := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    _ = A.det * ∑ j : Fin n, P t (f j.succ) * v j := by
      rw [← hvc, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    _ = _ := by rw [hall t ht]; ring

/-- The logarithmic slopes of a singular jet block are differences of those
of minors. This is an identity in the polynomial ring. -/
theorem cramer_differential {n : ℕ} (P : ℕ → I → K[X]) (f : Fin (n + 1) → I)
    (g : K[X]) (A : I → K[X])
    (hrec : ∀ i j, P (i + 1) j = g * derivative (P i j) + A j * P i j)
    (hfull : (block P f).det = 0)
    (hd : (block P (fun j : Fin n => f j.succ)).det ≠ 0) :
    let B := block P (fun j : Fin n => f j.succ)
    let M := B.cramer (fun i => P i.val (f 0))
    ∀ j, g * (derivative (M j) * B.det - M j * derivative B.det) =
      (A (f j.succ) - A (f 0)) * (M j * B.det) := by
  let B := block P (fun j : Fin n => f j.succ)
  let M := B.cramer (fun i => P i.val (f 0))
  let D := B.det
  have hall : ∀ t ≤ n, (∑ j : Fin n, P t (f j.succ) * M j) = P t (f 0) * D :=
    cramer_extra_row P f hfull hd
  let v := fun j : Fin n => g * (derivative (M j) * D - M j * derivative D) -
    (A (f j.succ) - A (f 0)) * (M j * D)
  have hBv : B *ᵥ v = 0 := by
    funext i
    change (∑ j : Fin n, P i.val (f j.succ) * v j) = 0
    have hdiff := congrArg derivative (hall i.val i.isLt.le)
    rw [derivative_sum, derivative_mul] at hdiff
    simp_rw [derivative_mul] at hdiff
    have hsucc := hall (i.val + 1) i.isLt
    simp_rw [hrec] at hsucc
    calc
      _ = (g * D) * (∑ j : Fin n, (derivative (P i.val (f j.succ)) * M j +
            P i.val (f j.succ) * derivative (M j))) -
          D * (∑ j : Fin n, (g * derivative (P i.val (f j.succ)) +
            A (f j.succ) * P i.val (f j.succ)) * M j) +
          (A (f 0) * D - g * derivative D) * (∑ j : Fin n, P i.val (f j.succ) * M j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        dsimp only [v]
        ring
      _ = _ := by rw [hdiff, hsucc, hall i.val i.isLt.le]; ring
  intro _ _ j
  exact sub_eq_zero.mp (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd hBv) j)
/-- Normalized jets obtained by removing the shifted monomials. -/
noncomputable def jet (g : K[X]) (A P : I → K[X]) : ℕ → I → K[X]
  | 0 => P
  | i + 1 => fun j => g * derivative (jet g A P i j) + A j * jet g A P i j

theorem degree_jet_le {D s : ℕ} {g : K[X]} {A P : I → K[X]}
    (hg : g.natDegree ≤ s) (ha : ∀ i, (A i).natDegree ≤ s) (hp : ∀ i, (P i).natDegree ≤ D)
    (t : ℕ) (i : I) : (jet g A P t i).natDegree ≤ D + s * t := by
  induction t with
  | zero => simpa [jet] using hp i
  | succ t ih =>
    rw [jet, mul_add, mul_one]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le.trans (Nat.add_le_add hg
        ((natDegree_derivative_le _).trans (Nat.sub_le _ _)))).trans (by omega)
    · exact (natDegree_mul_le.trans (Nat.add_le_add (ha i) ih)).trans (by omega)
variable {p : ℕ} [Fact p.Prime]

/-- Multiplication by a polynomial in `X^p` acts block by block on
polynomials of degree less than `p`. -/
theorem coeff_block {P Q : (ZMod p)[X]} (hP : derivative P = 0)
    (hQ : Q.natDegree < p) (b i : ℕ) (hi : i < p) :
    (P * Q).coeff (p * b + i) = P.coeff (p * b) * Q.coeff i := by
  rw [coeff_mul, sum_eq_single_of_mem (p * b, i) (by simp)]
  rintro ⟨a, d⟩ had hne
  have had' : a + d = p * b + i := mem_antidiagonal.mp had
  by_cases hd : d < p
  · apply mul_eq_zero_of_left
    by_contra hPa
    have hpda : p ∣ a := by
      cases a with
      | zero => exact dvd_zero _
      | succ a =>
        have h := congrArg (fun f : (ZMod p)[X] => f.coeff a) hP
        rw [coeff_derivative] at h
        have hz : (a : ZMod p) + 1 = 0 :=
          (mul_eq_zero.mp (h.trans (coeff_zero a))).resolve_left hPa
        exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hz)
    have ha : a ≡ p * b [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr hpda).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p b)).symm
    have hd' :=
      (ha.add_left_cancel (show a + d ≡ p * b + i [MOD p] by rw [had'])).eq_of_lt_of_lt hd hi
    exact hne (Prod.ext (by dsimp only; omega) hd')
  · exact mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt (hQ.trans_le (by omega)))

private theorem frobenius_deriv_zero (P : (ZMod p)[X]) : derivative (P ^ p) = 0 := by
  rw [derivative_pow, ZMod.natCast_self, map_zero, zero_mul, zero_mul]

private theorem clear_deriv_zero {D M : (ZMod p)[X]} (hd : D ≠ 0)
    (hm : derivative M * D - M * derivative D = 0) :
    derivative (M * D ^ (p - 1)) = 0 := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have h1 : D * (M * D ^ (p - 1)) = M * D ^ p := by
    rw [← mul_assoc, mul_comm D M, mul_assoc, ← pow_succ', Nat.sub_add_cancel hp]
  have h2 := congrArg derivative h1
  rw [derivative_mul] at h2
  conv_rhs at h2 => rw [derivative_mul, frobenius_deriv_zero, mul_zero, add_zero]
  apply mul_left_cancel₀ hd
  have h3 : D ^ p = D * D ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp]
  rw [h3] at h2
  linear_combination h2 + D ^ (p - 1) * hm

/-- Any relation between degree-`<p` polynomials over the differential constants
of the polynomial ring induces coefficient-field relations, one per block. -/
theorem relation_block {n : ℕ} (B W : Fin n → (ZMod p)[X]) (hB : ∀ i, (B i).natDegree < p)
    (hW : ∀ i, derivative (W i) = 0) (hz : ∑ i, W i * B i = 0) (b : ℕ) :
    ∑ i, (W i).coeff (p * b) • B i = 0 := by
  ext t
  rw [finsetSum_coeff, coeff_zero]
  by_cases ht : t < p
  · have he := congrArg (fun f : (ZMod p)[X] => f.coeff (p * b + t)) hz
    change (∑ i, W i * B i).coeff _ = (0 : (ZMod p)[X]).coeff _ at he
    rw [finsetSum_coeff, coeff_zero] at he
    refine Eq.trans (sum_congr rfl fun i _ => ?_) he
    rw [coeff_smul, smul_eq_mul, coeff_block (hW i) (hB i) b t ht]
  · exact sum_eq_zero fun i _ => by
      rw [coeff_smul, coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hB i) (by omega)), smul_zero]

/-- Scaled Wronskian criterion in degrees below the characteristic. -/
theorem wronskian_small_ne {n : ℕ} {g : (ZMod p)[X]} (hg : g ≠ 0)
    (B : Fin n → (ZMod p)[X]) (hb : ∀ i, (B i).natDegree < p)
    (hi : LinearIndependent (ZMod p) B) :
    (block (jet g 0 B) id).det ≠ 0 := by
  induction n with
  | zero => rw [Matrix.det_isEmpty]; exact one_ne_zero
  | succ n ih =>
    let P := jet g 0 B
    let A := block P (fun i : Fin n => i.succ)
    let M := A.cramer (fun i => P i.val 0)
    let D := A.det
    have hA : A = block (jet g 0 (B ∘ Fin.succ)) id := by
      ext i j : 1
      change jet g 0 B i.val j.succ = jet g 0 (B ∘ Fin.succ) i.val j
      generalize i.val = t
      induction t with
      | zero => rfl
      | succ t h => simp only [jet, h, Pi.zero_apply]
    have hD : D ≠ 0 := by
      rw [show D = A.det from rfl, hA]
      exact ih _ (fun i => hb i.succ) (hi.comp Fin.succ (fun _ _ => Fin.succ_inj.mp))
    intro hs
    have hder (i : Fin n) : derivative (M i * D ^ (p - 1)) = 0 := by
      apply clear_deriv_zero hD
      have h := cramer_differential P id g 0 (fun _ _ => rfl) hs hD i
      change g * (derivative (M i) * D - M i * derivative D) =
        (0 - 0) * (M i * D) at h
      rw [sub_self, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hg
    let W : Fin (n + 1) → (ZMod p)[X] := Fin.cons (-(D ^ p)) (fun i => M i * D ^ (p - 1))
    have hW : ∀ i, derivative (W i) = 0 := by
      intro i
      refine Fin.cases ?_ (fun j => hder j) i
      change derivative (-(D ^ p)) = 0
      rw [map_neg, frobenius_deriv_zero, neg_zero]
    have hW0 : ∑ i, W i * B i = 0 := by
      have he : ∑ i : Fin n, B i.succ * M i = B 0 * D :=
        cramer_extra_row P id hs hD 0 (Nat.zero_le _)
      rw [Fin.sum_univ_succ]
      change -(D ^ p) * B 0 + (∑ i : Fin n, M i * D ^ (p - 1) * B i.succ) = 0
      have hp : 0 < p := (Fact.out : Nat.Prime p).pos
      rw [show D ^ p = D * D ^ (p - 1) by rw [← pow_succ', Nat.sub_add_cancel hp]]
      have hr : ∑ i : Fin n, M i * D ^ (p - 1) * B i.succ =
          (∑ i : Fin n, B i.succ * M i) * D ^ (p - 1) := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      rw [hr, he]
      ring
    have hcontr := Fintype.linearIndependent_iff.mp hi _
      (relation_block B W hb hW hW0 D.natDegree) 0
    change (-(D ^ p)).coeff (p * D.natDegree) = 0 at hcontr
    rw [coeff_neg, neg_eq_zero, ← natDegree_pow, coeff_natDegree] at hcontr
    exact (leadingCoeff_ne_zero.mpr (pow_ne_zero p hD)) hcontr

/-- The scaled derivative used for ordinary (unnormalized) functions. -/
noncomputable def dOp (g f : (ZMod p)[X]) : (ZMod p)[X] := g * derivative f

theorem dOp_sum [Fintype I] (g : (ZMod p)[X]) (B : I → (ZMod p)[X])
    (c : I → ZMod p) (t : ℕ) :
    (dOp g)^[t] (∑ i, c i • B i) = ∑ i, c i • (dOp g)^[t] (B i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Function.iterate_succ_apply', ih, dOp, derivative_sum, Finset.mul_sum,
      map_smul, mul_smul_comm]

theorem dOp_ordinary (g : (ZMod p)[X]) (B : I → (ZMod p)[X]) (t : ℕ) (i : I) :
    (dOp g)^[t] (B i) = jet g 0 B t i := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih, dOp, jet,
      Pi.zero_apply, zero_mul, add_zero]

private theorem dvd_dOp {g f : (ZMod p)[X]} {n : ℕ} {x : ZMod p}
    (h : (X - C x) ^ (n + 1) ∣ f) :
    (X - C x) ^ n ∣ dOp g f := by
  obtain ⟨q, rfl⟩ := h
  unfold dOp
  rw [derivative_mul, derivative_pow_succ, derivative_X_sub_C]
  apply dvd_mul_of_dvd_right
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _

theorem dvd_dOp_iter {g f : (ZMod p)[X]} {n : ℕ} {x : ZMod p}
    (t : ℕ) (h : (X - C x) ^ (n + t) ∣ f) :
    (X - C x) ^ n ∣ (dOp g)^[t] f := by
  induction t generalizing n with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact dvd_dOp (ih (by convert h using 2; omega))

end Paley.Jets

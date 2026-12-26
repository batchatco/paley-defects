import PaleySignature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Vandermonde
open Finset Matrix ZMod
open scoped ComplexConjugate
namespace Paley.Frame
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Polynomial Real

theorem cheb_deg (n : ℕ) :
    (Chebyshev.C ℝ n).natDegree = n ∧ (n ≠ 0 → (Chebyshev.C ℝ n).Monic) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    have hm := h1.2 (by omega)
    have hd : (X*Chebyshev.C ℝ (↑(n+1:ℕ))).natDegree = n+2 := by
      rw [natDegree_X_mul hm.ne_zero,h1.1]
    have hl : (Chebyshev.C ℝ n).natDegree < (X*Chebyshev.C ℝ (↑(n+1:ℕ))).natDegree :=
      by rw [hd,h0.1];omega
    rw [Nat.cast_add,Nat.cast_ofNat,Chebyshev.C_add_two,← Nat.cast_one (R := ℤ),
      ← Nat.cast_add]
    exact ⟨(natDegree_sub_eq_left_of_natDegree_lt hl).trans hd,
      fun _ => (monic_X.mul hm).sub_of_left (degree_lt_degree hl)⟩

def basisCos (j : ℕ) : ℝ[X] := if j = 0 then 1 else Chebyshev.C ℝ j
def theta (i : HalfIndex p) : ℝ := 2*π*i.val/p
def nodes (i : HalfIndex p) := 2*cos (theta i)

theorem std_point (i j : HalfIndex p) :
    stdAddChar (point i*point j) = Complex.exp ((j.val:ℂ)*theta i*Complex.I) := by
  have he := ZMod.stdAddChar_coe (N := p) ((i.val:ℤ)*j.val)
  push_cast at he
  unfold point theta
  rw [he]
  push_cast
  congr 1
  ring

theorem even_real (i j : HalfIndex p) :
    evenDFT p i j = Complex.ofReal ((basisCos j.val).eval (nodes i)) := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j; simp [evenDFT,cosine,wt,point,basisCos]; ring
  simp only [evenDFT,of_apply,cosine,wt,hj,ite_false,mul_one,AddChar.map_neg_eq_conj,
    std_point,basisCos,nodes,Chebyshev.C_two_mul_real_cos]
  push_cast
  rw [← Complex.exp_conj]
  simp [Complex.cos]
  ring

theorem even_det (p : ℕ) [Fact p.Prime] :
    (evenDFT p).det = ((vandermonde (nodes (p := p))).det : ℂ) := by
  rw [det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun j => basisCos j.val)
    (by
      intro i; unfold basisCos; split
      · rename_i h; simp [h]
      exact (cheb_deg _).1)
    (by intro i; unfold basisCos; split; exact monic_one; next h => exact (cheb_deg _).2 h)]
  rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
  congr 1
  ext i j
  exact even_real i j

theorem nodes_anti : StrictAnti (nodes (p := p)) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh (i : HalfIndex p) : theta i ∈ Set.Icc (0:ℝ) π := by
    unfold theta
    refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
    have h : 2*(i.val:ℝ) ≤ p := by exact_mod_cast (show 2*i.val ≤ p by have := i.isLt;omega)
    linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]
  intro i j hij
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0:ℝ)<2)
  apply strictAntiOn_cos (hh i) (hh j)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (Nat.cast_lt.mpr hij) (by positivity)) hp

end
end Paley.Frame

import PaleyGauss
open Finset Matrix ZMod
open scoped ComplexConjugate
namespace Paley.Frame
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Real
open scoped Classical

def residues (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := univ.filter IsSquare

def weightDFT (p : ℕ) [Fact p.Prime] (equal : Bool) (x : ZMod p) : ℝ :=
  √(if x = 0 ∧ equal = false then 1 else 2) / √((p:ℝ) + if equal then 1 else 0)

def fourier (p : ℕ) [Fact p.Prime] (equal : Bool) :
    Matrix ↥(residues p) (Index p) ℂ :=
  .of fun x i => match i with
  | none => if x.val = 0 then 1 else 0
  | some a => weightDFT p equal x.val * stdAddChar (-(a*x.val))

theorem residues_card (hp : p % 4 = 1) : (residues p).card = (p+1)/2 := by
  have h (x : ZMod p) : 2*(if IsSquare x then 1 else 0 : ℤ) =
      1+quadraticChar (ZMod p) x+(if x = 0 then 1 else 0) := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hs : IsSquare x
    · rw [ite_eq_left hs,ite_eq_right hx,(quadraticChar_one_iff_isSquare hx).mpr hs];norm_num
    rw [ite_eq_right hs,ite_eq_right hx,quadraticChar_neg_one_iff_not_isSquare.mpr hs];norm_num
  have hh := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  rw [← mul_sum,sum_boole,sum_add_distrib,sum_add_distrib,sum_const,card_univ,ZMod.card,
    quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n];omega)] at hh
  simp only [nsmul_eq_mul,mul_one,sum_ite_eq',mem_univ,ite_true] at hh
  have hh' : 2*((residues p).card:ℤ) = (p:ℤ) + 0 + 1 := hh
  omega

theorem coeff_eq (b : Bool) (x : ZMod p) :
    (if IsSquare x then (weightDFT p b x : ℂ)^2 else 0) =
      (1+leg x+(if x = 0 then (if b then 1 else 0) else 0)) /
        ((p:ℂ)+if b then 1 else 0) := by
  by_cases hx : x = 0
  · subst x
    cases b <;> simp [weightDFT,leg,← Complex.ofReal_pow,div_pow,sq_sqrt,sq_sqrt (show 0 ≤ (p:ℝ)+1 by positivity)]; ring
  by_cases hs : IsSquare x
  · have hl : leg x = 1 := by rw [leg,(quadraticChar_one_iff_isSquare hx).mpr hs,Int.cast_one]
    cases b <;> simp [weightDFT,hl,hs,hx,← Complex.ofReal_pow,div_pow,sq_sqrt,sq_sqrt (show 0 ≤ (p:ℝ)+1 by positivity)] <;> ring
  have hl : leg x = -1 := by rw [leg,quadraticChar_neg_one_iff_not_isSquare.mpr hs];norm_num
  simp [hs,hl,hx]

theorem finite_gram (hp : p % 4 = 1) (b : Bool) (i j : ZMod p) :
    ((fourier p b)ᴴ * fourier p b) (some i) (some j) =
      ((if i = j then (p:ℂ) else 0)+leg (i-j)*(√p:ℂ)+(if b then 1 else 0)) /
        ((p:ℂ)+if b then 1 else 0) := by
  let S := residues p
  have h (x : ↥S) : star (fourier p b x (some i))*fourier p b x (some j) =
      (weightDFT p b x.val:ℂ)^2 * stdAddChar ((i-j)*x.val) := by
    simp only [fourier,of_apply,star_mul',Complex.star_def,Complex.conj_ofReal,
      ← AddChar.map_neg_eq_conj,neg_neg]
    rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply,h]
  rw [← sum_subtype S (p := fun x => x ∈ S) (fun _ => Iff.rfl)
    (fun x => (weightDFT p b x:ℂ)^2 * stdAddChar ((i-j)*x))]
  unfold S residues
  rw [sum_filter]
  have hx (x : ZMod p) :
      (if IsSquare x then (weightDFT p b x:ℂ)^2*stdAddChar ((i-j)*x) else 0) =
      (stdAddChar ((i-j)*x)+leg x*stdAddChar ((i-j)*x)+
        (if x = 0 then (if b then 1 else 0) else 0))/((p:ℂ)+if b then 1 else 0) := by
    rw [show (if IsSquare x then (weightDFT p b x:ℂ)^2*stdAddChar ((i-j)*x) else 0) = (if IsSquare x then (weightDFT p b x:ℂ)^2 else 0)*stdAddChar ((i-j)*x) by split <;> simp,coeff_eq,div_mul_eq_mul_div,add_mul,add_mul,one_mul]
    by_cases hz : x = 0 <;> simp [hz]
  simp_rw [hx]
  rw [← sum_div,sum_add_distrib,sum_add_distrib,ortho,← wave,wave_eq hp,wave_positive hp]
  simp only [sub_eq_zero,sum_ite_eq',mem_univ,ite_true]

end
end Paley.Frame

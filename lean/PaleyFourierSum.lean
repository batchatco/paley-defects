import PaleyConference
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
open Finset Matrix ZMod
open scoped ComplexConjugate
namespace Paley.Frame
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def leg (x : ZMod p) : ℂ := quadraticChar (ZMod p) x
def wave (a : ZMod p) := ∑ x : ZMod p, leg x * stdAddChar (a*x)

theorem ortho (a : ZMod p) :
    ∑ x, stdAddChar (a*x) = if a = 0 then (p:ℂ) else 0 := by
  split
  next h => simp [h,ZMod.card]
  next h => exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p h)

theorem leg_sq {a : ZMod p} (ha : a ≠ 0) : leg a ^ 2 = 1 := by
  unfold leg
  exact_mod_cast quadraticChar_sq_one ha

theorem leg_minus (hp : p % 4 = 1) : leg (-1 : ZMod p) = 1 := by
  have hs : IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff,ZMod.card];omega
  simp [leg,(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hs]

theorem wave_eq (hp : p % 4 = 1) (a : ZMod p) :
    wave a = leg a * wave (1 : ZMod p) := by
  by_cases ha : a = 0
  · subst a
    have hh := quadraticChar_sum_zero (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
    simp [wave,leg,← Int.cast_sum]; exact hh
  have h := Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun x => leg x * stdAddChar (1*x))
  unfold wave
  rw [← h,mul_sum]
  apply sum_congr rfl
  intro x _
  have hl : leg (a*x) = leg a * leg x := by simp [leg,map_mul]
  change _ = leg a * (leg (a*x) * stdAddChar (1*(a*x)))
  rw [hl,one_mul,← mul_assoc,← mul_assoc,← sq,leg_sq ha,one_mul]

theorem wave_sq (hp : p % 4 = 1) : wave (1 : ZMod p)^2 = (p:ℂ) := by
  have he : ∑ a : ZMod p, wave a * stdAddChar a = wave (1 : ZMod p)^2 := by
    rw [sq]
    conv_rhs => lhs; unfold wave
    rw [sum_mul]
    apply sum_congr rfl
    intro a _
    rw [wave_eq hp a,one_mul]
    ring
  rw [← he]
  unfold wave
  simp_rw [sum_mul,mul_assoc,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  have hh (x : ZMod p) : ∑ a, leg x*stdAddChar (a*x+a) =
      if x = -1 then (p:ℂ) else 0 := by
    simp_rw [show ∀ a : ZMod p, a*x+a=(x+1)*a from fun a => by ring]
    rw [← mul_sum,ortho]; simp only [add_eq_zero_iff_eq_neg]
    split
    next h => rw [h,leg_minus hp,one_mul]
    rw [mul_zero]
  simp_rw [hh]
  simp

theorem quadratic_wave (hp : p % 4 = 1) (a : ZMod p) :
    ∑ x, stdAddChar (a*x^2) = wave a + if a = 0 then (p:ℂ) else 0 := by
  rw [← sum_fiberwise_of_maps_to (g := fun x : ZMod p => x^2)
    (t := univ) (fun _ _ => mem_univ _),← ortho,wave,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have hh := quadraticChar_card_sqrts (F := ZMod p) (by rw [ZMod.ringChar_zmod_n];omega) y
  have h : ((univ.filter fun x : ZMod p => x^2 = y).card:ℂ) = leg y+1 := by
    rw [show (univ.filter fun x : ZMod p => x^2 = y) = {x : ZMod p | x^2 = y}.toFinset by
      ext; simp]
    unfold leg
    exact_mod_cast hh
  rw [sum_congr (s₂ := univ.filter fun x : ZMod p => x^2 = y)
    (g := fun _ => stdAddChar (a*y)) rfl (fun x hx => by rw [(mem_filter.mp hx).2]),
    sum_const,nsmul_eq_mul,h,add_mul,one_mul]

end
end Paley.Frame

import PaleyCosine
open Finset Matrix ZMod
open scoped ComplexConjugate
namespace Paley.Frame
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Real

theorem sign_pairs (n r : ℕ) (hn : n = 2*r+1) :
    (∏ i : Fin n, ∏ _j ∈ Ioi i, (-1:ℝ)) = (-1:ℝ)^r := by
  simp only [prod_const,Fin.card_Ioi,prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => n-1-i) n,sum_range_reflect (fun i => i) n]
  have h : ∑ i ∈ range n, i = r+2*(r*r) := by
    have ht := sum_range_id_mul_two n
    rw [hn, Nat.add_sub_cancel] at ht
    rw [hn]
    linarith
  rw [h,pow_add,pow_mul,neg_sq,one_pow,one_pow,mul_one]

theorem vandermonde_sign (hp : p % 4 = 1) :
    0 < (-1:ℝ)^(p/4) * (vandermonde (nodes (p := p))).det := by
  rw [det_vandermonde,← sign_pairs (p/2+1) (p/4) (by omega),← prod_mul_distrib]
  apply prod_pos
  intro i _
  rw [← prod_mul_distrib]
  apply prod_pos
  intro j hj
  rw [neg_one_mul,neg_sub]
  exact sub_pos.mpr (nodes_anti (mem_Ioi.mp hj))

theorem wave_positive (hp : p % 4 = 1) : wave (1 : ZMod p) = (√p:ℂ) := by
  let a : ℂ := ↑(√p)
  have pp := (Fact.out : p.Prime).pos
  have ha : a ≠ 0 := by unfold a; exact_mod_cast (ne_of_gt (sqrt_pos_of_pos (by positivity : (0:ℝ) < p)))
  have ha' : a^2 = p := by unfold a; norm_cast; exact sq_sqrt (by positivity)
  let M := a⁻¹ • evenDFT p
  have hm : M*M = 1 := by
    unfold M
    rw [Matrix.smul_mul,Matrix.mul_smul,even_square hp,smul_smul,smul_smul,
      ← sq,inv_pow,← ha',inv_mul_cancel₀ (pow_ne_zero 2 ha),one_smul]
  have ht : M.trace^2 = 1 := by
    unfold M
    rw [trace_smul,smul_eq_mul,even_trace hp,mul_pow,wave_sq hp,
      inv_pow,← ha',inv_mul_cancel₀ (pow_ne_zero 2 ha)]
  have hd : 0 < ((-1:ℂ)^(p/4)*M.det).re := by
    unfold M a
    rw [det_smul,even_det,mul_left_comm]
    rw [show (-1:ℂ) = ↑(-1:ℝ) by simp,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_inv,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_pos (by positivity) (vandermonde_sign hp)
  have hh := involution_trace M (by omega) hm ht hd
  unfold M at hh
  rw [trace_smul,smul_eq_mul,even_trace hp,inv_mul_eq_one₀ ha] at hh
  exact hh.symm

theorem gauss_exact (hp : p % 4 = 1) {a : ZMod p} (ha : a ≠ 0) :
    (∑ x, stdAddChar (a*x^2)) = leg a * (√p:ℂ) := by
  rw [quadratic_wave hp,wave_eq hp,wave_positive hp,ite_eq_right ha,add_zero]

end
end Paley.Frame

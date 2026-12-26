import PaleyDense

open Real Finset
open scoped Classical
namespace Paley.Raise
noncomputable section
variable {m n t p k d : ℕ} {r c ε η : ℝ}

open scoped ComplexConjugate
theorem phase_arc {z : ℂ} (hk : 2 ≤ k) (hz : ‖z‖ = 1)
    (hp : z^k = 1) (hne : z ≠ 1) :
    2*sin (π/k)^2 ≤ 1-z.re := by
  have he := Complex.norm_mul_exp_arg_mul_I z
  rw [hz,Complex.ofReal_one,one_mul] at he
  have he' : Complex.exp (k*((z.arg : ℂ)*Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul,he,hp]
  obtain ⟨l,hl⟩ := Complex.exp_eq_one_iff.mp he'
  have hv := congrArg Complex.im hl
  simp at hv
  have hn : l ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,zero_mul] at hv
    have ht := (mul_eq_zero.mp hv).resolve_left (by positivity)
    rw [ht] at he
    simp at he
    exact hne he.symm
  have hh : 1 ≤ |(l:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |l| by have := abs_pos.mpr hn; omega)
  have hv' := congrArg abs hv
  simp only [abs_mul,Nat.abs_cast,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)] at hv'
  have hs : 2*(π/k) ≤ |z.arg| := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hv',mul_le_mul_of_nonneg_right hh pi_pos.le]
  have h := cos_le_cos_of_nonneg_of_le_pi (by positivity) (Complex.abs_arg_le_pi z) hs
  rw [cos_abs,Complex.cos_arg (norm_ne_zero_iff.mp (by rw [hz]; norm_num)),
    hz,div_one,cos_two_mul'] at h
  linarith only [h,sin_sq_add_cos_sq (π/k)]

theorem phase_best {α : Type*} (B : Finset α) (hB : B.Nonempty)
    (f : α → ℂ) (hk : 2 ≤ k) (h : ∀ b ∈ B, f b ^ k = 1 ∧ ‖f b‖ = 1) :
    ∃ x ∈ B, sin (π/k)^2*((B.filter fun y => f y ≠ f x).card:ℝ) ≤
      (B.card:ℝ)-‖∑ y ∈ B, f y‖ := by
  let S := ∑ y ∈ B, f y
  have hp : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hB
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ B, ‖S‖^2 ≤ (B.card:ℝ)*(S*conj (f x)).re := by
    apply exists_le_of_sum_le hB
    rw [sum_const,nsmul_eq_mul,← mul_sum,← Complex.re_sum,← mul_sum,← map_sum]
    change _ ≤ (B.card:ℝ)*(S*conj S).re
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  refine ⟨x,hx,?_⟩
  have hh (y) (hy : y ∈ B) :
      2*sin (π/k)^2*(if f y ≠ f x then (1:ℝ) else 0) ≤ 1-(f y*conj (f x)).re := by
    split
    next hne =>
      rw [mul_one,← Complex.inv_eq_conj (h x hx).2,← div_eq_mul_inv]
      apply phase_arc hk
      · rw [norm_div,(h y hy).2,(h x hx).2,div_one]
      · rw [div_pow,(h y hy).1,(h x hx).1,div_one]
      · rwa [ne_eq,div_eq_one_iff_eq (norm_ne_zero_iff.mp (by rw [(h x hx).2];norm_num))]
    next he =>
      rw [not_ne_iff.mp he,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
        (h x hx).2]
      norm_num
  have hi := sum_le_sum hh
  rw [← mul_sum,sum_boole,sum_sub_distrib,sum_const,nsmul_eq_mul,← Complex.re_sum,← sum_mul] at hi
  apply le_of_mul_le_mul_left _ hp
  unfold S at hx'
  linarith only [hx',mul_le_mul_of_nonneg_left hi hp.le,
    sq_nonneg ((B.card:ℝ)-‖∑ y ∈ B, f y‖)]

theorem two_best {α : Type*} (B : Finset α) (hB : B.Nonempty)
    (f : α → ℂ) (h : ∀ b ∈ B, f b ^ 2 = 1 ∧ ‖f b‖ = 1) :
    ∃ x ∈ B, 2*((B.filter fun y => f y ≠ f x).card:ℝ) ≤
      (B.card:ℝ)-‖∑ y ∈ B, f y‖ := by
  let R := fun x => (B.filter fun y => f y ≠ f x).card
  obtain ⟨x,hx,hmin⟩ := exists_min_image B R hB
  have hlo : 2*R x ≤ B.card := by
    by_cases h0 : R x = 0
    · omega
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (B.filter fun y => f y ≠ f x).card by
      exact Nat.pos_of_ne_zero h0)
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    have he : (B.filter fun y => f y ≠ f z) = B.filter fun y => ¬ f y ≠ f x := by
      apply filter_congr
      intro y hy
      have hy' := sq_eq_one_iff.mp (h y hy).1
      have hz' := sq_eq_one_iff.mp (h z hz).1
      have hx' := sq_eq_one_iff.mp (h x hx).1
      grind
    have hc := card_filter_add_card_filter_not (s := B) (fun y => f y ≠ f x)
    rw [← he] at hc
    change R x + R z = _ at hc
    have := hmin z hz
    omega
  have he : ∑ y ∈ B, f y = (↑((B.card:ℝ)-2*R x):ℂ)*f x := by
    calc
      _ = ∑ y ∈ B, ((1:ℂ)-2*(if f y ≠ f x then (1:ℂ) else 0))*f x := by
        apply sum_congr rfl
        intro y hy
        rcases sq_eq_one_iff.mp (h y hy).1 with hy'|hy' <;>
          rcases sq_eq_one_iff.mp (h x hx).1 with hx'|hx' <;> rw [hy',hx'] <;> norm_num
      _ = _ := by
        rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_boole]
        unfold R
        push_cast
        ring
  refine ⟨x,hx,?_⟩
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hlo)),(h x hx).2,mul_one]
  unfold R
  linarith
end
end Paley.Raise

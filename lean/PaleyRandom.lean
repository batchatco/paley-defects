import PaleyDense
open Real Finset
open scoped Classical
namespace Paley.Barrier
noncomputable section
variable {N h n m d J p : ℕ} {μ δ γ η : ℝ}

def sign (b : Bool) : ℝ := if b then 1 else -1
def prob (μ : ℝ) (b : Bool) := (1 + sign b*μ)/2

theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
theorem prob_pos (hl : 0 ≤ μ) (hu : μ ≤ 1) (b : Bool) : 0 ≤ prob μ b := by
  cases b <;> simp [prob,sign] <;> linarith
theorem mass (μ : ℝ) : ∑ b, prob μ b = 1 := by
  rw [Fintype.sum_bool]; simp [prob,sign];ring

theorem one_mgf (hl : 0 ≤ μ) (hu : μ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (s : ℝ) (hs : |s| = 1) :
    ∑ b, prob μ b * exp (δ/8*(s*(sign b-μ))) ≤ exp (δ^2/16) := by
  have f (b : Bool) : exp (δ/8*(s*(sign b-μ))) ≤ 1+δ/8*(s*(sign b-μ))+δ^2/16 := by
    have ha : |δ/8*(s*(sign b-μ))| ≤ δ/4 := by
      rw [abs_mul,abs_mul,hs,one_mul,abs_of_pos (by positivity)]
      have := abs_sub (sign b) μ
      rw [sign_abs,abs_of_nonneg hl] at this
      nlinarith
    have hb := (abs_le.mp (abs_exp_sub_one_sub_id_le (ha.trans (by linarith)))).2
    have hc := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hc
    linarith
  apply le_trans (sum_le_sum (s := univ) fun b _ => mul_le_mul_of_nonneg_left (f b) (prob_pos hl hu b))
  rw [Fintype.sum_bool]
  simp only [prob,sign,ite_true,Bool.false_eq_true,ite_false]
  linarith only [add_one_le_exp (δ^2/16)]

variable {ι : Type} [Fintype ι]

def law (μ : ℝ) (a : ι → Bool) := ∏ i, prob μ (a i)
def deviation (μ : ℝ) (S : Finset ι) (s : ι → ℝ) (a : ι → Bool) :=
  ∑ i ∈ S, s i*(sign (a i)-μ)

theorem mgf (hl : 0 ≤ μ) (hu : μ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (S : Finset ι) (s : ι → ℝ) (hs : ∀ i, |s i| = 1) :
    ∑ a, law μ a * exp (δ/8 * deviation μ S s a) ≤ exp (S.card*(δ^2/16)) := by
  let f (i : ι) (b : Bool) := prob μ b * (if i ∈ S then exp (δ/8*(s i*(sign b-μ))) else 1)
  have he (a : ι → Bool) : law μ a * exp (δ/8 * deviation μ S s a) = ∏ i, f i (a i) := by
    unfold law deviation f
    rw [prod_mul_distrib,mul_sum,exp_sum,← prod_filter]
    simp
  simp_rw [he]
  rw [← Fintype.prod_sum]
  have hb (i : ι) : ∑ b, f i b ≤ if i ∈ S then exp (δ^2/16) else 1 := by
    by_cases hi : i ∈ S
    · simpa only [f,hi,ite_true] using one_mgf hl hu hd hd' _ (hs i)
    simp only [f,hi,ite_false,mul_one,mass,le_refl]
  have hp (i : ι) : 0 ≤ ∑ b, f i b := by
    apply sum_nonneg
    intro b _
    apply mul_nonneg (prob_pos hl hu _)
    split <;> positivity
  have h := Finset.prod_le_prod₀ (s := univ) (fun i _ => hp i) (fun i _ => hb i)
  rw [← prod_filter] at h
  simpa [exp_nat_mul] using h


theorem simultaneous {κ : Type} [Fintype κ] (hl : 0 ≤ μ) (hu : μ ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (S : κ → Finset ι) (s : κ → ι → ℝ) (hs : ∀ k i, |s k i| = 1)
    (hn : ∀ k, (S k).card = n)
    (hc : (Fintype.card κ:ℝ) < exp (n*(δ^2/16))) :
    ∃ a : ι → Bool, ∀ k, deviation μ (S k) (s k) a < δ*n := by
  let W := exp (n*(δ^2/16))
  let F := fun k a => exp (δ/8*deviation μ (S k) (s k) a)
  have hh : ∑ a, law μ a * (∑ k, F k a) ≤ (Fintype.card κ:ℝ)*W := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply le_trans (sum_le_card_nsmul _ _ W ?_)
    · rw [card_univ,nsmul_eq_mul]
    intro k _
    have h := mgf hl hu hd hd' (S k) (s k) (hs k)
    rw [hn] at h
    exact h
  have hw : 0 < W := exp_pos _
  have ht : ∑ a : ι → Bool, law μ a = 1 := by
    unfold law
    rw [← Fintype.prod_sum (fun (_ : ι) => prob μ)]
    simp only [mass,prod_const_one]
  by_contra! h
  have hb (a : ι → Bool) : W * W ≤ ∑ k, F k a := by
    obtain ⟨k,hk⟩ := h a
    refine le_trans ?_ (single_le_sum (f := fun k => F k a) (fun _ _ => (exp_pos _).le)
      (mem_univ k))
    unfold W F
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hk hd.le]
  have h1 := sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_left (hb a)
    (show 0 ≤ law μ a from prod_nonneg fun i _ => prob_pos hl hu _))
  rw [← sum_mul,ht,one_mul] at h1
  exact (h1.trans hh).not_gt (mul_lt_mul_of_pos_right hc hw)
end
end Paley.Barrier

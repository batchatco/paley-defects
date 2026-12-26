import PaleyRandomBox
open Real Finset
open scoped Classical
namespace Paley.Barrier
noncomputable section
variable {N h n m d J p : ℕ} {μ δ γ η : ℝ}

abbrev Board (N : ℕ) := Fin N → Fin N → Bool
def flip (a : Board N) (u v : Fin N → Bool) (i j : Fin N) :=
  sign (u i)*sign (v j)*sign (a i j)
def count (a : Board N) (B : Finset (Fin N)) (u v : Fin N → Bool) (i : Fin N) :=
  (B.filter fun j => flip a u v i j = -1).card
def extreme (n r : ℕ) := 4*r < n ∨ 3*n < 4*r

variable {a : Board N}

theorem row_flip (a : Board N) (B : Finset (Fin N)) (u v : Fin N → Bool) (i : Fin N) :
    ∑ j ∈ B, flip a u v i j = (B.card:ℝ)-2*count a B u v i := by
  unfold count
  rw [← sum_boole,mul_sum]
  conv_rhs => lhs; rw [show (B.card:ℝ) = ∑ _ ∈ B, (1:ℝ) by simp]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold flip
  cases u i <;> cases v j <;> cases a i j <;> norm_num [sign]

theorem Good.transpose (ha : Good μ δ a h) : Good μ δ (Function.swap a) h := by
  intro A B hA hB u v
  rw [sum_comm,mul_right_comm]
  simpa only [Function.swap,mul_comm (sign (v _)) (sign (u _))] using ha B A hB hA v u

theorem Good.upper (ha : Good μ δ a h) (hm : 0 ≤ μ)
    (A B : Finset (Fin N)) (hA : h ≤ A.card) (hB : h ≤ B.card)
    (u v : Fin N → Bool) :
    ∑ i ∈ A, ∑ j ∈ B, flip a u v i j ≤ (μ+δ)*A.card*B.card := by
  have hi (i j : Fin N) : flip a u v i j ≤
      sign (u i)*sign (v j)*(sign (a i j)-μ)+μ := by
    unfold flip
    cases u i <;> cases v j <;> cases a i j <;> norm_num [sign] <;> linarith
  apply le_trans (sum_le_sum (s := A) fun i _ => sum_le_sum (s := B) fun j _ => hi i j)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [ha A B hA hB u v]

theorem Good.few (ha : Good μ δ a h) (hm : 0 ≤ μ) (hd : μ+δ ≤ 1/2)
    (hp : 0 < h) (A B : Finset (Fin N)) (hB : h ≤ B.card)
    (u v : Fin N → Bool) :
    (A.filter fun i => extreme B.card (count a B u v i)).card < h := by
  let r := count a B u v
  let T := A.filter fun i => extreme B.card (r i)
  let w := fun i => if 3*B.card < 4*r i then !(u i) else u i
  have he (i : Fin N) (hi : i ∈ T) : (B.card:ℝ)/2 < ∑ j ∈ B, flip a w v i j := by
    have hr := (mem_filter.mp hi).2
    unfold extreme at hr
    by_cases hh : 3*B.card < 4*r i
    · have h' : 3*(B.card:ℝ) < 4*r i := by exact_mod_cast hh
      have hw (j : Fin N) : flip a w v i j = -flip a u v i j := by
        unfold flip w
        rw [ite_eq_left hh]
        cases u i <;> cases v j <;> cases a i j <;> norm_num [sign]
      simp_rw [hw,sum_neg_distrib,row_flip]
      unfold r at h'
      linarith
    · have h' : 4*(r i:ℝ) < B.card := by exact_mod_cast hr.resolve_right hh
      have hw (j : Fin N) : flip a w v i j = flip a u v i j := by
        unfold flip w
        rw [ite_eq_right hh]
      simp_rw [hw,row_flip]
      unfold r at h'
      linarith
  change T.card < h
  by_contra! hh
  have hs := sum_lt_sum_of_nonempty (card_pos.mp (hp.trans_le hh)) he
  rw [sum_const,nsmul_eq_mul] at hs
  have hx := ha.upper hm T B hh hB w v
  linarith only [hs,hx,mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (T.card:ℝ)*B.card by positivity)]

theorem Good.mean (ha : Good μ δ a h) (hn : h ≤ N) :
    |(∑ i, ∑ j, sign (a i j)) - μ*N^2| ≤ δ*N^2 := by
  have ht : h ≤ (univ : Finset (Fin N)).card := by simpa
  have hu := ha univ univ ht ht (fun _ => true) (fun _ => true)
  have hl := ha univ univ ht ht (fun _ => false) (fun _ => true)
  simp [sign,sum_sub_distrib] at hu hl
  unfold sign
  rw [abs_le]
  constructor <;> linarith

end
end Paley.Barrier

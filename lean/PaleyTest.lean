import PaleyExtreme
open Real Finset
open scoped Classical
namespace Paley.Barrier
noncomputable section
variable {N h n m d J p : ℕ} {μ δ γ η : ℝ}

variable {e r E L q t : ℕ}

theorem ag (a b : ℕ) : 2*a*b ≤ a^2+b^2 := by
  have h : 2*(a:ℤ)*b ≤ (a:ℤ)^2+(b:ℤ)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
  exact_mod_cast h

def slots (n r e : ℕ) := (e-r)+(e-(n-r))

theorem slots_small (hr : ¬ extreme n r) (he : e ≤ n) : n*slots n r e ≤ e^2 := by
  unfold slots
  unfold extreme at hr
  by_cases h : r ≤ e
  · by_cases h' : n-r ≤ e
    · rw [show e-r+(e-(n-r)) = 2*e-n by omega]
      have ha : 2*e-n+n = 2*e := by omega
      nlinarith [congrArg (n*·) ha, Nat.sub_add_cancel he]
    · rw [show e-(n-r) = 0 by omega,add_zero]
      have ha : e-r+r = e := by omega
      nlinarith [congrArg (n*·) ha,Nat.mul_le_mul_left n (show n ≤ 4*r by omega),
        show 4*n*e ≤ n^2+4*e^2 by linarith only [ag n (2*e)]]
  · rw [show e-r = 0 by omega,zero_add]
    by_cases h' : n-r ≤ e
    · have ha : e-(n-r)+(n-r) = e := by omega
      nlinarith [congrArg (n*·) ha,Nat.mul_le_mul_left n (show n ≤ 4*(n-r) by omega),
        show 4*n*e ≤ n^2+4*e^2 by linarith only [ag n (2*e)]]
    rw [show e-(n-r) = 0 by omega];simp

theorem box_small (x : Fin d → ℕ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ n)
    (ha : J*(∏ i, x i) ≤ L*e) (hb : L ≤ n^d) (hr : ¬ extreme n r) :
    J*(∏ i, slots n r (x i)) ≤ e*(∏ i, x i) := by
  let P := ∏ i, x i
  have hp : 0 < P := prod_pos fun i _ => (hx i).1
  have hh := prod_le_prod (s := univ) fun i _ => slots_small hr (hx i).2
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow] at hh
  have hu := (Nat.mul_le_mul_right (∏ i, slots n r (x i)) ha).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))
  apply Nat.le_of_mul_le_mul_left _ hp
  unfold P
  linarith only [hu,Nat.mul_le_mul_left e hh]

theorem test_arith (hd : 1 ≤ d) (he : 0 < e)
    (ha : J*E ≤ L*e) (hm : 2*m*e ≤ t) (hq : q^2*e ≤ t) :
    q*(J*E)+m*(e*E) ≤ d*(t+J)*E+d*J*L := by
  have hw : q*J*e + m*e^2 ≤ t*e + J^2 := by
    have h1 : 2*(q*e)*J ≤ (q*e)^2 + J^2 := ag _ _
    linarith only [h1,Nat.mul_le_mul_right e hm,Nat.mul_le_mul_right e hq,Nat.zero_le (J^2)]
  have h1 := Nat.mul_le_mul_right E hw
  have h2 := Nat.mul_le_mul_left J ha
  have h3 : t ≤ d*(t+J) := by nlinarith
  have h4 : J ≤ d*J := Nat.le_mul_of_pos_left _ hd
  apply Nat.le_of_mul_le_mul_left _ he
  linarith only [h1,h2,Nat.mul_le_mul_right (E*e) h3,Nat.mul_le_mul_right (L*e) h4]


/-- We permit any L and any positive e ≤ n in (A).
The printed values L and min_i x_i are included. -/
def Blocked (a : Board N) (t : ℕ) : Prop :=
  ∀ (A B : Finset (Fin N)) (u v : Fin N → Bool) (d J e L : ℕ) (x : Fin d → ℕ),
    1 ≤ d → 0 < e → e ≤ B.card → (∀ i, 1 ≤ x i ∧ x i ≤ B.card) →
    J*(∏ i, x i) ≤ L*e → L ≤ B.card^d →
    J*(∑ i ∈ A, ∏ j, slots B.card (count a B u v i) (x j)) ≤
      d*(t+J)*(∏ i, x i)+d*J*L

theorem Good.blocked {a : Board N} (ha : Good μ δ a h)
    (hm : 0 ≤ μ) (hd : μ+δ ≤ 1/2) (hp : 2 ≤ h) (hn : h ≤ N)
    (ht : h*N^2 ≤ t) : Blocked a t := by
  intro A B u v d J e L x hd' he hen hx h1 h2
  let Q := A.filter fun i => extreme B.card (count a B u v i)
  have hA : A.card ≤ N := by simpa using card_le_univ A
  have hB : B.card ≤ N := by simpa using card_le_univ B
  have hx' : 2*A.card*e ≤ t := by
    apply le_trans _ ht
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul hp hA) (hen.trans hB)
  have hq : Q.card^2*e ≤ t := by
    apply le_trans _ ht
    by_cases hh : h ≤ B.card
    · have hw : Q.card < h := ha.few hm hd (by omega) A B hh u v
      rw [sq,sq,← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul hw.le (hw.le.trans hn)) (hen.trans hB)
    · rw [mul_comm h]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left ((card_filter_le _ _).trans hA) 2) (by omega)
  refine le_trans ?_ (test_arith hd' he h1 hx' hq)
  have heq (T : Finset (Fin N)) (c : ℕ) : T.card*c = ∑ _ ∈ T, c := by simp
  rw [mul_sum,heq Q,heq A]
  unfold Q
  rw [sum_filter]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  next =>
    
    apply Nat.le_add_right_of_le
    apply Nat.mul_le_mul_left
    apply prod_le_prod
    intro j _
    have h := (hx j).2
    unfold slots
    omega
  next hr =>
    rw [zero_add]
    exact box_small x hx h1 h2 hr
end
end Paley.Barrier

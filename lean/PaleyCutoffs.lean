import PaleyMultiplicity

/-! The integer arithmetic of Section 5. No asymptotic or real-number
rounding assumptions. R is the cutoff and P is the coefficient degree. -/
namespace Paley

structure Window (p t n e J : ℕ) : Prop where
  proper : 2*t < p
  pos : 0 < e
  size : 0 < n
  nj : n ≤ J
  jt : 100*J ≤ t
  budget : 600*e*J ≤ n^2

structure Cutoffs (p n e J b R P N M : ℕ) : Prop where
  width : b = 4*e-2
  total : R = 2*J+4*e
  cap : P = 47*J
  block : N = 197*e*J/n
  remainder : M = 3*N+b
  small : b < n
  long : b < N
  short : M < n
  char : P+b < p
  roots : (b+1)*(P+b) < (n-b)*(N-b)
  cost : 2*M^2 < 6*J*e*N
  blocks : 20*(R/N+1)*N ≤ 47*J

variable {p t n e J b R P N M : ℕ}

theorem Window.small (w : Window p t n e J) : 600*e ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ w.size
  exact (Nat.mul_le_mul_left _ w.nj).trans (w.budget.trans_eq (sq n))

theorem Window.cutoffs (w : Window p t n e J) :
    Cutoffs p n e J (4*e-2) (2*J+4*e) (47*J) (197*e*J/n) (3*(197*e*J/n)+(4*e-2)) := by
  let b := 4*e-2
  let N := 197*e*J/n
  let M := 3*N+b
  have he := w.pos
  have hn := w.size
  have hnj := w.nj
  have hs := w.small
  have hb : b+2 = 4*e := by unfold b; omega
  have hej : n ≤ e*J := hnj.trans (Nat.le_mul_of_pos_left _ he)
  have hu : N*n ≤ 197*e*J := Nat.div_mul_le_self _ _
  have hl : 196*e*J ≤ N*n := by
    have h : 197*e*J < N*n+n := Nat.lt_div_mul_add hn
    linarith only [h,hej]
  have hn1 : 196*e ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ hn
    exact (Nat.mul_le_mul_left _ hnj).trans hl
  have hn2 : 600*N ≤ 197*n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    linarith only [hu,w.budget]
  have hM : M < n := by unfold M; omega
  have hbn : 99*n ≤ 100*(n-b) := by omega
  have hNb : 192*e*J ≤ (N-b)*n := by
    have h := Nat.mul_le_mul_right n (show b ≤ 4*e by omega)
    rw [Nat.sub_mul]
    have h' := Nat.mul_le_mul_left (4*e) hnj
    have : 192*e*J + b*n ≤ N*n := by linarith only [hl,h,h']
    omega
  have hroot : (b+1)*(47*J+b) < (n-b)*(N-b) := by
    have ha := Nat.mul_le_mul (show b+1 ≤ 4*e by omega)
      (show 100*(47*J+b) ≤ 4701*J by omega)
    have hlow := Nat.mul_le_mul_left 99 hNb
    have hprod := Nat.mul_le_mul_right (N-b) hbn
    linarith only [ha,hlow,hprod,show 0 < e*J by omega]
  have hcost : 2*M^2 < 6*J*e*N := by
    have hv : 49*M ≤ 148*N := by unfold M; omega
    have hx := Nat.mul_le_mul hv hv
    have hy := Nat.mul_le_mul_left N (show 600*N ≤ 197*(e*J) by omega)
    have hpos := Nat.mul_pos (show 0 < e*J by omega) (show 0 < N by omega)
    linarith only [hx,hy,hpos]
  have hblocks : 20*((2*J+4*e)/N+1)*N ≤ 47*J := by
    have hdiv := Nat.div_mul_le_self (2*J+4*e) N
    linarith only [hdiv,hn2,hs,hnj]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by omega,by omega,hM,
    by have := w.jt; have := w.proper; omega,hroot,hcost,hblocks⟩


/-- Even paying for floor(R/N)+1 blocks (at least ceil(R/N)), the
one-dimensional remainder bound cannot absorb all the relations. -/
theorem descent_contradiction (w : Window p t n e J)
    (c : Cutoffs p n e J b R P N M) {a ν : ℕ}
    (ha : a ≤ 4*e*R) (hv : J*e ≤ ν + 4*e^2)
    (h9 : (P+1)*ν ≤ 2*R*a + (R/N+1)*(2*M^2)) : False := by
  have he := w.pos
  have hj := w.nj
  have hs := w.small
  have hR := c.total
  have hp := c.cap
  have hν : 99*J*e ≤ 100*ν := by
    linarith only [hv, Nat.mul_le_mul_right e (show 400*e ≤ J by omega)]
  have hR' : 100*R ≤ 201*J := by omega
  have h1 := Nat.mul_le_mul_left J hν
  have h2 := Nat.mul_le_mul_left (2*R) ha
  have h3 := Nat.mul_le_mul_left e (Nat.mul_le_mul hR' hR')
  have h4 := Nat.mul_le_mul_left (R/N+1) c.cost.le
  have h5 := Nat.mul_le_mul_left (J*e) c.blocks
  have h6 := Nat.mul_le_mul_right ν (show 47*J ≤ P+1 by omega)
  have h7 := Nat.mul_pos (Nat.mul_pos (show 0 < J by omega) (show 0 < J by omega)) he
  linarith only [h1,h2,h3,h4,h5,h6,h7,h9]

open Polynomial

/-- Section 5 has two possible outcomes for a relation space: (9), or a
nonzero interpolated G with all its prescribed zeros. Both are impossible
in the explicit window. This is the target interface for the grid proof. -/
theorem exclude_descent [Fact p.Prime] (B : Finset (ZMod p))
    (w : Window p t B.card e J) (c : Cutoffs p B.card e J b R P N M)
    {a ν : ℕ} (ha : a ≤ 4*e*R) (hv : J*e ≤ ν + 4*e^2)
    (outcome : (P+1)*ν ≤ 2*R*a + (R/N+1)*(2*M^2) ∨
      ∃ G : (ZMod p)[X][X], G ≠ 0 ∧ G.natDegree ≤ b ∧
        (∀ i ≤ b, (G.coeff i).natDegree ≤ P+b) ∧
        ∀ u ∈ B, (X - C (-u))^N ∣ G.eval (C u)) : False := by
  rcases outcome with h | ⟨G,hn,hb,hg,hd⟩
  · exact descent_contradiction w c ha hv h
  · exact c.roots.not_ge (bivariate_multiplicity c.char B G hn hb hg hd)

end Paley

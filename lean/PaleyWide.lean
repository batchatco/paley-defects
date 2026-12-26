import PaleyRank

/-! A stronger two-variable numerical window for the normalized relations.
This file does not assume or assert that a grid agreement produces them. -/
namespace Paley
open Module
variable {p t n e J b R P N M : ℕ}

structure Wide (p t n e J : ℕ) : Prop where
  proper : 2*t < p
  pos : 0 < e
  size : 0 < n
  nj : n ≤ J
  jt : 100*J ≤ t
  budget : 500*e*J ≤ n^2

theorem Window.wide (w : Window p t n e J) : Wide p t n e J :=
  ⟨w.proper,w.pos,w.size,w.nj,w.jt,by linarith only [w.budget,Nat.zero_le (e*J)]⟩

structure WideCutoffs (p n e J b R P N M : ℕ) : Prop where
  width : b = 4*e-2
  total : R = 2*J+4*e
  cap : P = 159*J/4
  block : N = 165*e*J/n
  remainder : M = 3*N+b
  long : b < N
  short : M < n
  char : P+b < p
  roots : (b+1)*(P+b) < (n-b)*(N-b)
  cost : 100*M^2 ≤ 302*J*e*N
  blocks : 100*(R/N+1)*N ≤ 234*J

theorem Wide.small (w : Wide p t n e J) : 500*e ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ w.size
  exact (Nat.mul_le_mul_left _ w.nj).trans (w.budget.trans_eq (sq n))

theorem Wide.cutoffs (w : Wide p t n e J) :
    WideCutoffs p n e J (4*e-2) (2*J+4*e) (159*J/4) (165*e*J/n)
      (3*(165*e*J/n)+(4*e-2)) := by
  let b := 4*e-2
  let N := 165*e*J/n
  let M := 3*N+b
  have he := w.pos
  have hn := w.size
  have hnj := w.nj
  have hs := w.small
  have hb : b+2 = 4*e := by unfold b; omega
  have hej : n ≤ e*J := hnj.trans (Nat.le_mul_of_pos_left _ he)
  have hu : N*n ≤ 165*e*J := Nat.div_mul_le_self _ _
  have hl : 165*e*J < N*n+n := Nat.lt_div_mul_add hn
  have hn1 : 164*e ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ hn
    linarith only [hl,hej,Nat.mul_le_mul_left (164*e) hnj]
  have hn2 : 500*N ≤ 165*n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    linarith only [hu,w.budget]
  have hM : M < n := by unfold M; omega
  have hbn : 496*n ≤ 500*(n-b) := by omega
  have hNb : 161*e*J ≤ (N-b)*n := by
    rw [Nat.sub_mul]
    have : 161*e*J + b*n ≤ N*n := by
      linarith only [hl,congrArg (fun z : ℕ => z*n) hb,Nat.mul_le_mul_left (4*e) hnj,hn]
    omega
  have hroot : (b+1)*(159*J/4+b) < (n-b)*(N-b) := by
    have ha := Nat.mul_le_mul (show b+1 ≤ 4*e by omega)
      (show 500*(159*J/4+b) ≤ 19879*J by omega)
    linarith only [ha,Nat.mul_le_mul_left 496 hNb,Nat.mul_le_mul_right (N-b) hbn,
      show 0 < e*J by omega]
  have hcost : 100*M^2 ≤ 302*J*e*N := by
    have hv : 41*M ≤ 124*N := by unfold M; omega
    have hy := Nat.mul_le_mul_left N (show 500*N ≤ 165*(e*J) by omega)
    linarith only [Nat.mul_le_mul hv hv,hy,Nat.zero_le (N*(e*J))]
  have hblocks : 100*((2*J+4*e)/N+1)*N ≤ 234*J := by
    linarith only [Nat.div_mul_le_self (2*J+4*e) N,hn2,hs,hnj,Nat.zero_le J]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by omega,hM,by have := w.jt; have := w.proper; omega,
    hroot,hcost,hblocks⟩

theorem wide_contradiction (w : Wide p t n e J)
    (c : WideCutoffs p n e J b R P N M) {a ν : ℕ}
    (ha : a ≤ 4*e*R) (hv : J*e ≤ ν + 4*e^2)
    (h9 : (P+1)*ν ≤ 2*R*a + (R/N+1)*M^2) : False := by
  have he := w.pos
  have hj := w.nj
  have hs := w.small
  have hR := c.total
  have hp := c.cap
  have hν : 496*J*e ≤ 500*ν := by
    linarith only [hv, Nat.mul_le_mul_right e (show 500*e ≤ J by omega)]
  have hR' : 500*R ≤ 1004*J := by omega
  have h1 := Nat.mul_le_mul (show 159*J ≤ 4*(P+1) by omega) hν
  have h2 := Nat.mul_le_mul_left (2*R) ha
  have h3 := Nat.mul_le_mul_left e (Nat.mul_le_mul hR' hR')
  have h4 := Nat.mul_le_mul_left (R/N+1) c.cost
  have h5 := Nat.mul_le_mul_left (J*e) c.blocks
  have h7 := Nat.mul_pos (Nat.mul_pos (show 0 < J by omega) (show 0 < J by omega)) he
  linarith only [h1,h2,h3,h4,h5,h7,h9]

/-- The strengthened numerical contradiction for normalized families. -/
theorem wide_exclusion [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {B : Finset (ZMod p)} (A : Coeffs p V) (w : Wide p t B.card e J)
    (c : WideCutoffs p B.card e J b R P N M)
    {a ν : ℕ} (ha : a ≤ 4*e*R) (hv : J*e ≤ ν + 4*e^2)
    (hl : (P+1)*ν ≤ 2*R*a + finrank (ZMod p) V)
    (present : ∀ x : V, x ≠ 0 → ∃ s q F, q < R ∧ Presented A x B s q b P N F) :
    False := by
  have hr := relation_rank A c.long c.remainder.symm.le c.short c.char c.roots present
  exact wide_contradiction w c ha hv (hl.trans (Nat.add_le_add_left hr _))
end Paley

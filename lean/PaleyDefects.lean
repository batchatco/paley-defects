import PaleyCutoffs

/-! Defects use the manuscript's addition convention. Zero is always allowed.
Inequalities are cleared of positive denominators before entering ℕ. -/
namespace Paley
open Finset

section Field
variable {p : ℕ} [Fact p.Prime]

/-- Each row has its own preferred coset. -/
noncomputable def exceptions (B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (a : ZMod p) : Finset (ZMod p) := by
  classical
  exact B.filter fun b => a+b ≠ 0 ∧ ¬ ∃ h : H, a+b = ↑(c a * h.val)

noncomputable def rowCount (B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (a : ZMod p) : ℕ :=
  (exceptions B H c a).card

noncomputable def defect (A B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) : ℕ := ∑ a ∈ A, rowCount B H c a

theorem no_zero_exception (B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (a : ZMod p) : -a ∉ exceptions B H c a := by
  classical
  simp [exceptions]

end Field
variable {ι : Type*} {p d m n t e J D : ℕ}

/-- Left and right sides in equation (4). -/
def sliceCount (A : Finset ι) (r : ι → ℕ) (d e J : ℕ) :=
  J * ∑ a ∈ A, (e-r a)^d

def sliceCost (mT d e J : ℕ) :=
  d*(mT+J)*e^d + d*J*(e^d+(J-1)*(e^d-(e-1)^d))

/-- Equation (5) after multiplication by dJ. -/
def gapBound (m t d e J D : ℕ) : Prop :=
  m*e*J ≤ d*J*D + d*t*e + 2*d*e*J + d^2*J^2

theorem power_loss (e r d : ℕ) : e*e^d ≤ e*(e-r)^d + d*e^d*r := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ (e-r)]
    have h := Nat.mul_le_mul_left e ih
    have h' := Nat.mul_le_mul_left (e*(e-r)^d) (show e ≤ e-r+r by omega)
    have h'' := Nat.mul_le_mul_left (e*r) (Nat.pow_le_pow_left (Nat.sub_le e r) d)
    linarith only [h,h',h'']

/-- Lemma 4, (4) implies (5), including rows with r ≥ e and J = 1. -/
theorem gap_of_slice (A : Finset ι) (r : ι → ℕ) (he : 0 < e)
    (h : sliceCount A r d e J ≤ sliceCost t d e J) :
    gapBound A.card t d e J (∑ a ∈ A, r a) := by
  have hl := sum_le_sum (s := A) (fun a _ => power_loss e (r a) d)
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at hl
  have hd : e*(e^d-(e-1)^d) ≤ d*e^d := by
    rw [Nat.mul_sub]
    have := power_loss e 1 d
    rw [mul_one] at this
    omega
  have hc := Nat.mul_le_mul (Nat.sub_le J 1) hd
  unfold sliceCount sliceCost at h
  unfold gapBound
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos he (n := d))
  linarith only [Nat.mul_le_mul_left J hl, Nat.mul_le_mul_left e h,
    Nat.mul_le_mul_left (d*J) hc]


/-- Theorem 1, first assertion, conditional only on the two-dimensional
slice inequality for the specified instance. -/
theorem explicit_of_slice [Fact p.Prime] (A B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (he : 0 < e)
    (h : sliceCount A (rowCount B H c) 2 e J ≤ sliceCost (Nat.card H) 2 e J) :
    A.card*e*J ≤ 2*J*defect A B H c + 2*Nat.card H*e + 4*e*J + 4*J^2 := by
  exact gap_of_slice A _ he h

/-- Parameters for the second assertion. Taking floor(4t/m)+1 works
even when 4t/m is integral and avoids any divisibility case split. -/
theorem parameters (ht : 0 < t) (hp : 2*t < p) (hm : 500 ≤ m)
    (hmn : m*n ≤ t) (hsize : 6000*t ≤ m*n^2) (hcost : 2000000*t^2 ≤ m^3*n^2) :
    ∃ e J, Window p t n e J ∧ 4*t ≤ m*J ∧ 6000*t*e ≥ m*n^2 ∧ 200*J ≤ 3*m*e := by
  let J := 4*t/m + 1
  let e := n^2/(600*J)
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this] at hsize
    omega
  have hmt := (Nat.le_mul_of_pos_right m hn).trans hmn
  have hmj : 4*t ≤ m*J := (Nat.lt_mul_div_succ _ (show 0 < m by omega)).le
  have hjt : m*J ≤ 5*t := by
    unfold J; rw [mul_add, mul_one]
    have := Nat.mul_div_le (4*t) m
    omega
  have hnj : n ≤ J := Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < m)
  have hJ : 0 < J := hn.trans_le hnj
  have hj : 100*J ≤ t := by linarith only [hjt,Nat.mul_le_mul_right J hm]
  have hb : 600*e*J ≤ n^2 := by
    unfold e
    linarith only [Nat.mul_div_le (n^2) (600*J)]
  have hf : n^2 < 600*J*(e+1) := Nat.lt_mul_div_succ _ (by omega)
  have hfloor : m*n^2 ≤ 6000*t*e := by
    have ha := Nat.mul_lt_mul_of_pos_left hf (show 0 < m by omega)
    have hc := Nat.mul_le_mul_right (e+1) hjt
    linarith only [ha,hc,hsize]
  have he : 0 < e := by
    by_contra! h
    have : e = 0 := Nat.eq_zero_of_le_zero h
    rw [this,mul_zero] at hfloor
    omega
  have hc : 200*J ≤ 3*m*e := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < m by omega) ht)
    linarith only [Nat.mul_le_mul_left t hjt,Nat.mul_le_mul_left (m^2) hfloor,hcost]
  exact ⟨e,J,⟨hp,he,hn,hnj,hj,hb⟩,hmj,hfloor,hc⟩

theorem quantitative_of_gap (ht : 0 < t) (hp : 2*t < p) (hm : 500 ≤ m)
    (hmn : m*n ≤ t) (hsize : 6000*t ≤ m*n^2) (hcost : 2000000*t^2 ≤ m^3*n^2)
    (gap : ∀ e J, Window p t n e J → gapBound m t 2 e J D) :
    (m*n)^2 ≤ 30000*t*D := by
  obtain ⟨e,J,w,hj,he,hc⟩ := parameters ht hp hm hmn hsize hcost
  have hg := gap e J w
  unfold gapBound at hg
  have hme : m*e ≤ 5*D := by
    apply Nat.le_of_mul_le_mul_left _ (w.size.trans_le w.nj)
    linarith only [hg,Nat.mul_le_mul_right e hj,Nat.mul_le_mul_right J hc,
      Nat.mul_le_mul_right (e*J) hm,Nat.zero_le (m*e*J)]
  linarith only [Nat.mul_le_mul_left m he,Nat.mul_le_mul_left t hme]

theorem balanced_parameters (hn : 0 < n) (ht : n^2 ≤ t) (hb : 20^5*t^2 ≤ n^5) :
    500 ≤ n ∧ 6000*t ≤ n*n^2 ∧ 2000000*t^2 ≤ n^3*n^2 := by
  have hs : 20^5 ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hn (n := 4))
    linarith only [hb,Nat.mul_le_mul ht ht]
  have h : 6000*t ≤ n*n^2 := by
    by_contra! h
    have hp := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hn (Nat.pow_pos hn (n := 2)))
    have hq := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (by decide : 0 < 6000)
      (lt_of_lt_of_le (Nat.pow_pos hn) ht))
    linarith only [hp,hq,Nat.mul_le_mul_left n hb,Nat.mul_le_mul_right (t^2) hs,
      Nat.zero_le (t^2)]
  exact ⟨by omega,h,by linarith only [hb,Nat.zero_le (t^2)]⟩
end Paley

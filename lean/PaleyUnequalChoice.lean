import PaleyAdaptiveResult

/-! Choose the initial label width and pole cutoff for unequal sets. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}

variable {m F : ℕ}

theorem width_choice (hf : 0 < F) (hn : F ≤ n) :
    ∃ e, 0 < e ∧ F*e ≤ n ∧ n ≤ 2*F*e := by
  let e := n/F
  have he : 1 ≤ e := (Nat.le_div_iff_mul_le hf).mpr (by simpa)
  have hl : F*e ≤ n := Nat.mul_div_le _ _
  have hu : n < F*(e+1) := by
    have := Nat.mod_add_div n F
    have := Nat.mod_lt n hf
    rw [mul_add,mul_one]; unfold e; omega
  exact ⟨e,he,hl,by linarith only [hu,Nat.le_mul_of_pos_right F he]⟩

theorem pole_choice (hm : 0 < m) (ht : m ≤ t) (hd : 1 ≤ d) :
    ∃ J, 8*d*t ≤ m*J ∧ m*J ≤ 9*d*t := by
  let J := (8*d*t+m-1)/m
  have hh : 8*d*t ≤ m*J := by
    have := Nat.mod_add_div (8*d*t+m-1) m
    have := Nat.mod_lt (8*d*t+m-1) hm
    unfold J; omega
  have hu : m*J ≤ 8*d*t+m-1 := Nat.mul_div_le _ _
  exact ⟨J,hh,by linarith only [hu,ht,Nat.le_mul_of_pos_left t hd,Nat.sub_le (8*d*t+m) 1]⟩

def expense (H : ℕ) := 128*layers H^3*overhead H

theorem uneq_bounds (hd : 1 ≤ d) (hk : 256*d^2 ≤ K) (hf : 2048*K ≤ F)
    (hm : 0 < m) (hn : 0 < n) (ht : m*n ≤ t)
    (ha : 128*d^3*F*t ≤ m^2*n) (he : F*e ≤ n) (he' : n ≤ 2*F*e)
    (hj : 8*d*t ≤ m*J) (hj' : m*J ≤ 9*d*t) :
    4*K*J < t ∧ 8*(2*d*e) ≤ J ∧ d*(2*d*e) ≤ J ∧ 16*d ≤ m ∧
    4*d^2*J ≤ m*e := by
  have ht' : 0 < t := (Nat.mul_pos hm hn).trans_le ht
  have h1 : 128*d^3*F ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hm hn)
    linarith only [ha,Nat.mul_le_mul_left (128*d^3*F) ht]
  have h2 : 36*K*d < m := by
    have h3 : d ≤ d^3 := Nat.le_self_pow (by decide) _
    have hp : 0 < K := by nlinarith
    linarith only [h1,Nat.mul_le_mul h3 hf,show 0 < d*K by positivity]
  have h3 : 16*d ≤ m := by
    have hp : 1 ≤ K := by nlinarith
    linarith only [Nat.le_mul_of_pos_left d hp,h2,Nat.zero_le d]
  have h4 : n ≤ J := by
    apply Nat.le_of_mul_le_mul_left _ hm
    exact ht.trans ((Nat.le_mul_of_pos_left t (by omega : 0 < 8*d)).trans hj)
  have h5 : 0 < F := by nlinarith
  refine ⟨?_,?_,?_,h3,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := m)
    linarith only [Nat.mul_le_mul_left (4*K) hj',Nat.mul_lt_mul_of_pos_right h2 ht']
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right e (show 8*(2*d) ≤ F by nlinarith)).trans (he.trans h4)
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right e (show d*(2*d) ≤ F by nlinarith)).trans (he.trans h4)
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hm h5)
    linarith only [ha,Nat.mul_le_mul_left (4*d^2*F) hj',Nat.mul_le_mul_left (m^2) he',
      Nat.zero_le (d^3*F*t)]

end
end Paley.Raise

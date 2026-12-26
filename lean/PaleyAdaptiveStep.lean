import PaleyAdaptiveRoot

/-! Rounding and preservation of the size conditions. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}

def roomFor (n K E q H i : ℕ) : Prop :=
  128*K*E*(8*q)*(H+2)^i ≤ n*H^i

theorem room_start {i : ℕ} (hH : 0 < H) (hs : roomFor n K E q H i) :
    128*K*E*(8*q) ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < H^i by positivity)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show H ≤ H+2 by omega) i)).trans hs

theorem room_step {i : ℕ} (hH : 0 < H) (he : H ≤ E)
    (hs : roomFor n K E q H (i+1)) :
    ∃ h, 0 < h ∧ h ≤ E ∧ E ≤ H*h ∧ roomFor n K (E+h) q H i := by
  let h := (E+H-1)/H
  have hh : E ≤ H*h := by
    have := Nat.mod_add_div (E+H-1) H
    have := Nat.mod_lt (E+H-1) hH
    unfold h; omega
  have hu : H*h ≤ E+H-1 := Nat.mul_div_le _ _
  have hl : h ≤ E := by
    by_contra! hx
    have hh' := Nat.mul_le_mul_left H (show E+1 ≤ h by omega)
    rw [mul_add,mul_one] at hh'
    have := Nat.le_mul_of_pos_left E hH
    omega
  have hpos : 0 < h := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hh
    omega
  refine ⟨h,hpos,hl,hh,?_⟩
  have hf : (E+h)*H ≤ E*(H+2) := by linarith only [he,hu,Nat.sub_le (E+H) 1]
  unfold roomFor at *
  rw [pow_succ,pow_succ] at hs
  apply Nat.le_of_mul_le_mul_right _ hH
  linarith only [hs,Nat.mul_le_mul_left (128*K*(8*q)*(H+2)^i) hf]

theorem select_ratio (hK : 0 < K) (he : 0 < E) (hq : 0 < q)
    (hn : 128*K*E*(8*q) ≤ n) :
    ∃ u, 8*q ≤ u ∧ u ≤ n ∧ 128*K*E*u ≤ n ∧ n ≤ 256*K*E*u := by
  let c := 128*K*E
  have hc : 0 < c := by unfold c; positivity
  let u := n / c
  have hu : 8*q ≤ u := (Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm]; exact hn)
  have hm : c*u ≤ n := Nat.mul_div_le _ _
  refine ⟨u,hu,(Nat.le_mul_of_pos_left _ hc).trans hm,hm,?_⟩
  have hh : n < c*(u+1) := by
    have := Nat.mod_add_div n c
    have := Nat.mod_lt n hc
    rw [mul_add,mul_one]; unfold u; omega
  have := Nat.le_mul_of_pos_right c (by omega : 0 < u)
  unfold c at *
  linarith only [hh,this]


theorem next_cutoff {i u : ℕ} (hq : 1 ≤ q) (hu : 8*q ≤ u)
    (hm : M*u ≤ 2*R) (ht : R ≤ n*q^(i+1)) (hj : j ≤ M)
    (hh : h ≤ E) (hn : 128*K*E*u ≤ n) (hr : n < j) (hk : i+2 ≤ K) :
    j+j+i*h ≤ 4*j ∧ j+j+i*h ≤ n*q^i ∧ j+j+i*h+h+h ≤ R := by
  have hl : 128*K*E ≤ n :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < u)).trans hn
  rw [mul_assoc] at hl
  have h1 : i*h ≤ K*E := Nat.mul_le_mul (by omega) hh
  have h2 : E ≤ K*E := Nat.le_mul_of_pos_left _ (by omega)
  have h3 := (Nat.mul_le_mul hj hu).trans hm
  have h4 : 4*j*q ≤ R := by linarith only [h3]
  have h5 := Nat.le_mul_of_pos_right (4*j) hq
  rw [pow_succ,← mul_assoc] at ht
  have h6 := Nat.le_of_mul_le_mul_right (h4.trans ht) hq
  omega

theorem next_field (hK : 1 ≤ K) (hw : K*R+2*E < p)
    (hs : R < s) (hp : s+R < p) (hr : j+h+h ≤ R) :
    j < s+h ∧ s+h+j < p ∧ K*j+2*(E+h) < p := by
  have ht := Nat.mul_le_mul_left K hr
  rw [mul_add,mul_add] at ht
  have := Nat.le_mul_of_pos_left h hK
  omega

end
end Paley.Raise

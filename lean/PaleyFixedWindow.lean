import PaleyFiniteGap

/-! A conservative choice of parameters for fixed dimension. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}

theorem fixed_window (hk : 2 ≤ k) (he : 1 ≤ E) (hK : k ≤ K)
    (hn : 128*K*E*q ≤ n) (hq : 2 ≤ q) (hr : n < R)
    (hs : R < s) (hp : s+R < p) (hw : K*R+2*E < p)
    (hm : R ≤ M*q) (hm' : M < R) :
    Window p n s E k R (K*R) (M/4) (M/4) M (2*E-2) := by
  have h1 : 128*K*E ≤ n := (Nat.le_mul_of_pos_right _ (by omega : 0 < q)).trans hn
  have h2 : 128*K*E ≤ M :=
    Nat.le_of_mul_le_mul_right (hn.trans (hr.le.trans hm)) (by omega : 0 < q)
  have hke : E ≤ K*E := Nat.le_mul_of_pos_left _ (by omega)
  have hke' : (k-1)*(2*E-2) ≤ K*(2*E) := Nat.mul_le_mul (by omega) (by omega)
  rw [← mul_assoc, mul_comm K 2, mul_assoc] at hke'
  rw [mul_assoc] at h1 h2
  refine ⟨hk,he,hs,hp,by omega,by omega,by omega,le_rfl,by omega,hm',?_⟩
  have hR : R ≤ K*R := Nat.le_mul_of_pos_left _ (by omega)
  have ha : (2*E-2+1)*(K*R+(2*E-2)) ≤ (2*E)*(2*(K*R)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hb : n*M ≤ (2*(n-(2*E-2)))*(8*(M/4-(2*E-2))) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hc := Nat.mul_le_mul_left (128*K*E) hm
  have hd := Nat.mul_le_mul_right M hn
  have hpos : 0 < K*R*E := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) he
  linarith only [ha,hb,hc,hd,hpos]


theorem fixed_blocks (hq : 2 ≤ q) (hm : R ≤ M*q) (hu : M*q ≤ 2*R)
    (hl : 0 < L) (hw : M ≤ 8*L) :
    (R+L-1)/L * M^2 * q ≤ 36*R^2 := by
  have hb : (R+L-1)/L ≤ 9*q := by
    apply Nat.le_of_mul_le_mul_right _ hl
    refine (Nat.div_mul_le_self _ _).trans ?_
    have h := Nat.mul_le_mul_right q hw
    have h' : L ≤ L*q := Nat.le_mul_of_pos_right _ (by omega)
    linarith only [hm,h,h',Nat.sub_le (R+L) 1]
  have hh := Nat.mul_le_mul_right (M^2*q) hb
  have hs := Nat.pow_le_pow_left hu 2
  linarith only [hh,hs]


theorem fixed_cutoff (hq : 2 ≤ q) (hn : q ≤ n) (hr : n < R)
    (hu : R ≤ n*q^(k-1)) (hk : 2 ≤ k) :
    ∃ M, R ≤ M*q ∧ M*q ≤ 2*R ∧ M < R ∧ M ≤ n*q^(k-2) := by
  have h : 0 < q := by omega
  let M := (R+q-1)/q
  have hl : R ≤ M*q := by
    have := Nat.mod_add_div (R+q-1) q
    rw [mul_comm q] at this
    have ha := Nat.mod_lt (R+q-1) h
    unfold M; omega
  have hh : M*q ≤ R+q-1 := Nat.div_mul_le_self _ _
  refine ⟨M,hl,by omega,?_,?_⟩
  · have := Nat.mul_le_mul_left M hq
    omega
  · rw [show k-1 = k-2+1 by omega, pow_succ,← mul_assoc] at hu
    by_contra! hbad
    have := Nat.mul_le_mul_right q (show n*q^(k-2)+1 ≤ M by omega)
    rw [add_mul,one_mul] at this
    omega

end
end Paley.Raise

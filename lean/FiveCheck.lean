import PaleyFixedSchedule
import PaleyTheoremOne
import PaleyFifteen

/-! Grid separation for arbitrary polynomial images, including zero.
The conclusions assert vanishing of the normalized Laurent coefficient array. -/
open Polynomial Finset
namespace Paley.Norm
variable {p e t J : ℕ} [Fact p.Prime]

theorem separate_two (B : Finset (ZMod p)) (w : Wide p t B.card e J)
    (Q : Box p e) (Z : Fin J → Box p e)
    (hag : ∀ v : Fin 2 → ZMod p, (∀ i, v i ∈ B) →
      boxValue Q v * ((X+C (v 0))*(X+C (v 1)))^(t+J) =
      ∑ l, (∑ i, ∑ j, Z l i j * (X+C (v 0))^i.val * (X+C (v 1))^j.val)
        * weight t J l v) :
    start t (2*e-1) Z = 0 := by
  by_contra hne
  have he := w.pos
  let h := 2*e-1
  let R := 2*J+4*e
  have hr : h+J ≤ R := by unfold h R; omega
  have hf : Family B (p-t+2*e-1) R (4*e-2) J e := by
    rw [show 4*e-2 = 2*h by unfold h;omega]
    apply family_of_start w rfl (by omega) rfl Q Z hne
    intro k hk v hv
    rw [start_grid Z v hr hk,← hag v hv,common,
      show R+t-h = R-h-J+(t+J) by omega,pow_add]
    ring
  obtain ⟨a,ν,ha,hν,hv,L,D,hg⟩ := family_system (159*J/4) hf
  have hdim : a ≤ 4*e*R := ha.trans (by
    rw [mul_comm (4*e)]
    exact Nat.mul_le_mul_left _ (by omega))
  exact hv.not_gt (normalized_descent w rfl rfl hdim hν L D hg)
end Paley.Norm

namespace Paley.Raise
open Growing
variable {p e t J E d K n : ℕ}

theorem fixed_ratio (hd : 1 ≤ d) (hk : 1 ≤ K) (he : 1 ≤ E)
    (hn : 256*K*E ≤ n) (hc : 3*J*(256*K*E)^(d-1) ≤ n^d) :
    ∃ q, 2 ≤ q ∧ 128*K*E*q ≤ n ∧ n ≤ 256*K*E*q ∧ 3*J ≤ n*q^(d-1) := by
  let q := n / (128*K*E)
  have hp : 0 < 128*K*E := by positivity
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by linarith)
  have hh := Nat.mod_add_div n (128*K*E)
  have hb := Nat.mod_lt n hp
  have hu : n ≤ 256*K*E*q := by
    have := Nat.mul_le_mul_left (128*K*E) hq
    unfold q at *
    linarith
  refine ⟨q,hq,Nat.mul_div_le _ _,hu,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (256*K*E)^(d-1))
  apply hc.trans
  calc
    n^d = n*n^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel hd]
    _ ≤ n*(256*K*E*q)^(d-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
    _ = _ := by rw [mul_pow];ring

theorem separate_many [Fact p.Prime] (B : Finset (ZMod p)) (hd : 1 ≤ d)
    (ht : 2*t < p) (he : 0 < e) (hs : 2*d*e ≤ E) (hj : 8*E ≤ J)
    (hr : d*E ≤ J) (hK : factor d ≤ K) (hp : 16*K*J < t)
    (hn : 256*K*E ≤ B.card) (hc : 3*J*(256*K*E)^(d-1) ≤ B.card^d)
    (z : Data p d e J)
    (hag : ∃ f ∈ images p d e, ∀ v, (∀ i, v i ∈ B) →
      cleared t z v = nodes v ^ (t+J) * f v) :
    initial t z = 0 := by
  by_contra hne
  have h1 : 1 ≤ K := (show 0 < factor d by unfold factor; positivity).trans_le hK
  have hl : e ≤ E := (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*d)).trans hs
  obtain ⟨q,hq,hlo,hhi,hj'⟩ := fixed_ratio hd h1 (he.trans_le hl) hn hc
  have hx : J ≤ K*J := Nat.le_mul_of_pos_left _ h1
  rw [mul_assoc] at hp
  have hh := Nat.mul_le_mul_left K (show 2*J+d*E ≤ 3*J by omega)
  rw [← mul_assoc,mul_comm K 3,mul_assoc] at hh
  have ha := initial_from_array hd hne hag (by omega) he hl (by omega) (by omega)
  have hf := initial_fraction hd (he.trans_le hl) hs hj hr
    ((Nat.mul_le_mul_right ((E-e+1)^(d-1)) (show J ≤ J+d+(E-e)+1 by omega)).trans ha)
  have hw := fixed_plan (p := p) (s := p-t+(E-1)) (R := 2*J+d*E)
    hd (he.trans_le hl) (by decide : 0 < 8) hq hK hlo hhi (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hm := (lt_div_iff₀ (by positivity)).mp (hw.sound B)
  rw [mul_comm] at hm
  exact hm.not_ge (by exact_mod_cast hf)

/-- One integer M(d) for all four little-o hypotheses of Lemma 5(ii). -/
theorem separate_fixed (hd : 2 ≤ d) :
    ∃ M : ℕ, 0 < M ∧ ∀ (p t e J : ℕ) [Fact p.Prime] (B : Finset (ZMod p)),
      2*t < p → 0 < e → M*e ≤ B.card → M*e ≤ J → M*J < t →
      M*(J*e^(d-1)) ≤ B.card^d →
      ∀ z : Data p d e J, (∃ f ∈ images p d e, ∀ v, (∀ i, v i ∈ B) →
        cleared t z v = nodes v ^ (t+J)*f v) → initial t z = 0 := by
  let K := factor d
  let L := 256*K*(2*d)
  let M := 1+L+8*(2*d)+d*(2*d)+16*K+3*L^(d-1)
  refine ⟨M,by unfold M;omega,?_⟩
  intro p t e J hp B ht he hn hj hu hc z hag
  apply separate_many B (by omega) ht he (le_refl (2*d*e)) _ _ (le_refl K) _ _ _ z hag
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right e (show 8*(2*d) ≤ M by unfold M;omega)).trans hj
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right e (show d*(2*d) ≤ M by unfold M;omega)).trans hj
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right J (by unfold M;omega)) hu
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right e (show L ≤ M by unfold M;omega)).trans hn
  · rw [← mul_assoc (256*K),mul_pow,show 3*J*((256*K*(2*d))^(d-1)*e^(d-1)) =
        3*L^(d-1)*(J*e^(d-1)) by unfold L; ring]
    exact (Nat.mul_le_mul_right _ (show 3*L^(d-1) ≤ M by unfold M;omega)).trans hc

end Paley.Raise

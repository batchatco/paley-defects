import PaleySharpReady

/-! Full square-root profile. Interpolation stops the descent at dimension I+1. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}
open Real
variable {i I : ℕ}

set_option maxHeartbeats 800000 in
theorem sharp_plan (r : Rates δ τ a g)
    (ready : ∀ j ≥ I, Ready δ τ a g (level τ j) j)
    (hi : I ≤ i)
    (he : level τ i+1 ≤ δ*E) (hn : (E:ℝ)*exp (level τ i) ≤ n)
    (hr : 0 < R) (ht : (R:ℝ) ≤ n*potential g (level τ i) (level τ I))
    (hs : R < s) (hp : s+R < p) (hw : scaleK a (level τ i)*R+2*E < p) :
    Plan p n s E (i+1) R (fracAt (level τ i)*R*(E:ℝ)^i) := by
  induction i using Nat.strong_induction_on generalizing s R E with
  | h i ih =>
    have b := ready i hi
    have hz := b.pos
    have he0 : 0 < E := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,mul_zero] at he
      linarith
    by_cases hb : R ≤ n
    · exact .base (by unfold fracAt; positivity) hb
    have hI : I < i := by
      by_contra! hh
      rw [show i = I by omega] at ht
      simp only [potential,sub_self,mul_zero,exp_zero,mul_one] at ht
      exact hb (by exact_mod_cast ht)
    cases i with
    | zero => omega
    | succ i =>
      have h := b.room r (by omega) he hn (by omega : n < R)
      obtain ⟨L,N,A,w,f⟩ := h.round
      have win := sharp_window h f hs hp hw
      have ht' := sharp_charge h f
      let z := level τ (i+1)
      let v := level τ i
      have hd := r.eps
      refine .descend win (β := fracAt z/stepLoss δ*(E:ℝ)^i)
        (by unfold fracAt stepLoss; positivity) ht' ?_
      intro j hj hj'
      obtain ⟨_,hv,hsmall,hm,hc⟩ := level_move r.positive.1 (rfl : z = level τ (i+1))
        (rfl : v = level τ i) hd b.move
      obtain ⟨h',x,hpos,hle,hx,hx',hxE,hxlo,hn'⟩ := round_height r hz hm hsmall he hn
      obtain ⟨q,hq,hq1,hq2,hq3⟩ := box_width h hj hle hx hx'
      have hme := sharp_mean_input hd r.tau hsmall hx.le hx' hxlo
      have hu := sharp_gain (by omega : 1 ≤ i+1) he0 hd hx.le hxE hq1 hq2 hme
      have hb' := contract_field h f hj' hj hq3 hle
      obtain ⟨hs',hp',hw'⟩ := next_field h.basic.1 hw hs hp hb'
      have hK : scaleK a v ≤ scaleK a z :=
        Nat.ceil_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv r.positive.2.1.le))
      have hw'' := lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.mul_le_mul_right (j+q+i*h') hK) (2*(E+h'))) hw'
      have hcut := contract_power f r.positive.2.1 hz.le r.pos b.contract hc hn ht hj' hq3
      have he' : v+1 ≤ δ*↑(E+h':ℕ) := by
        rw [Nat.cast_add]
        linarith only [hv,he,mul_nonneg hd.le (Nat.cast_nonneg h')]
      have hnext := ih i (by omega) (by omega) he' hn'
        (by omega : 0 < j+q+i*h') hcut hs' hp' hw''
      change Plan p n s E (i+1) j (fracAt z/stepLoss δ*(E:ℝ)^i*j)
      have hj0 : 0 < j := by omega
      exact Plan.via_box n q h' (by omega : 1 ≤ i+1) hq hpos
        (by unfold fracAt stepLoss; positivity) (show j+q+i*h' ≤ s by omega)
        (by omega) hu hnext

end
end Paley.Raise

import PaleyAdaptiveStep

/-! Repeated descent and enlargement with one fixed fractional threshold. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}

theorem adaptive_plan {i : ℕ} (hH : 1 ≤ H) (he : H ≤ E) (hq : 1 ≤ q)
    (hK : 256*(i+1)^2*loss H ≤ K)
    (hn : roomFor n K E q H i)
    (hr : 0 < R) (ht : R ≤ n*q^i)
    (hs : R < s) (hp : s+R < p) (hw : K*R+2*E < p) :
    Plan p n s E (i+1) R ((R : ℝ) * (E : ℝ)^i / ↑(loss H)) := by
  have hd := loss_pos H
  induction i generalizing s R E with
  | zero =>
    rw [pow_zero,mul_one] at ht
    exact .base (by positivity) ht
  | succ i ih =>
    have he' : 0 < E := by omega
    by_cases hb : R ≤ n
    · exact .base (by positivity) hb
    have hk : i+2 ≤ K := by
      have := (Nat.le_mul_of_pos_right _ hd).trans hK
      nlinarith
    obtain ⟨u,hu,hun,hnl,hnu⟩ := select_ratio (by omega : 0 < K) he' hq (room_start hH hn)
    have hu2 : 2 ≤ u := by omega
    have hut := ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show q ≤ u by omega) _))
    obtain ⟨M,hm,hm',hmr,_⟩ := fixed_cutoff (k := i+2) hu2 hun (by omega : n < R)
      hut (by omega)
    have w := fixed_window (by omega : 2 ≤ i+2) he' hk hnl hu2 (by omega : n < R)
      hs hp hw hm hmr
    have hl := w.block
    have hb' := fixed_blocks hu2 hm hm' hl (by omega)
    have hg := fixed_saving (by omega : 2 ≤ i+2) he' hu2 hd hK hnu hb' (by omega) hr
    refine .descend w (β := (E : ℝ)^i/(32768*↑(loss H))) (by positivity) hg ?_
    intro j hj hj'
    obtain ⟨h,hpos,hle,hh,hn'⟩ := room_step hH he hn
    obtain ⟨ha,ht',hr'⟩ := next_cutoff hq hu hm' ht hj' hle hnl hj hk
    obtain ⟨hs',hp',hw'⟩ := next_field (by omega : 1 ≤ K) hw hs hp hr'
    have hK' : 256*(i+1)^2*loss H ≤ K := by
      apply le_trans _ hK
      gcongr
      omega
    have hnext := ih (by omega : H ≤ E+h) hK' hn'
      (by omega : 0 < j+j+i*h) ht' hs' hp' hw'
    have hj0 : 0 < j := by omega
    change Plan p n s E (i+1) j ((E:ℝ)^i/(32768*↑(loss H))*j)
    exact Plan.via_box n j h (by omega : 1 ≤ i+1) (by omega) hpos (by positivity)
      (show j+j+i*h ≤ s by omega) (by omega) (adaptive_gain (by omega : 1 ≤ i+1) he' hle hh ha) hnext

end
end Paley.Raise

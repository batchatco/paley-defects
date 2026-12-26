import SixCheck
import PaperCheck

open Real Finset
open scoped Classical
namespace Paley.Raise
noncomputable section
variable {m n t p k d : ℕ} {r c ε η : ℝ}

theorem dense_numbers (hr : 0 < r) (hu : r ≤ 1)
    (hm : 100000000 ≤ (m:ℝ)*r^2) (hn : 100000 ≤ (n:ℝ)*r)
    (ht : 100*n ≤ t) (hs : r*t ≤ (m:ℝ)*n) :
    ∃ e J : ℕ, 0 < e ∧ n ≤ J ∧ 100*J ≤ t ∧ 500*e*J ≤ n^2 ∧
      ∀ D : ℕ, m*e*J ≤ 2*J*D + 2*t*e + 4*e*J + 4*J^2 →
        r*m*n ≤ 9000*(D:ℝ) := by
  have hm' : (100000000:ℝ) ≤ m :=
    hm.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (show 0 ≤ 1-r^2 by nlinarith)])
  have hn' : (100000:ℝ) ≤ n := hn.trans (by nlinarith)
  have mp : 0 < (m:ℝ) := by linarith
  have np : 0 < (n:ℝ) := by linarith
  have ht' : 100*(n:ℝ) ≤ t := by exact_mod_cast ht
  let J := max n ⌈4*(t:ℝ)/m⌉₊
  let e := ⌊(n:ℝ)*r/2100⌋₊
  have hl : n ≤ J := le_max_left _ _
  have hp : (0:ℝ) < J := np.trans_le (by exact_mod_cast hl)
  have hj : 4*(t:ℝ) ≤ J*(m:ℝ) := (div_le_iff₀ mp).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hv : (J:ℝ) ≤ max (n:ℝ) (4*(t:ℝ)/m+1) := by
    unfold J
    rw [Nat.cast_max]
    exact max_le_max le_rfl (Nat.ceil_lt_add_one (by positivity)).le
  have hjt : 100*J ≤ t := by
    suffices (J:ℝ) ≤ t/100 by exact_mod_cast (show 100*(J:ℝ) ≤ t by linarith)
    apply hv.trans
    refine max_le (by linarith) ?_
    rw [← le_sub_iff_add_le,div_le_iff₀ mp]
    nlinarith [mul_nonneg (show 0 ≤ (t:ℝ)/100-1 by linarith) (show 0 ≤ (m:ℝ)-100000000 by linarith)]
  have hju : (J:ℝ)*r ≤ 4.1*n := by
    apply (le_div_iff₀ hr).mp
    apply hv.trans
    refine max_le ((le_div_iff₀ hr).mpr (by nlinarith)) ?_
    rw [← le_sub_iff_add_le,div_le_iff₀ mp]
    field_simp
    nlinarith [mul_nonneg mp.le (show 0 ≤ (n:ℝ)/10-r by linarith)]
  have he : (e:ℝ) ≤ n*r/2100 := Nat.floor_le (by positivity)
  have he' : (n:ℝ)*r/2150 ≤ e := by
    have := Nat.lt_floor_add_one ((n:ℝ)*r/2100)
    unfold e
    linarith
  have ep : (0:ℝ) < e := lt_of_lt_of_le (by positivity) he'
  refine ⟨e,J,by exact_mod_cast ep,hl,hjt,?_,?_⟩
  · have h1 := mul_le_mul_of_nonneg_right he hp.le
    have h2 := mul_le_mul_of_nonneg_right hju np.le
    exact_mod_cast (show 500*(e:ℝ)*J ≤ (n:ℝ)^2 by linarith only [h1,h2,sq_nonneg (n:ℝ)])
  intro D hD
  have hd : (m:ℝ)*e*J ≤ 2*(J:ℝ)*D + 2*(t:ℝ)*e + 4*(e:ℝ)*J + 4*(J:ℝ)^2 := by exact_mod_cast hD
  have h3 : 400*(J:ℝ) ≤ (m:ℝ)*e := by
    apply le_of_mul_le_mul_right _ hr
    linarith only [hju,mul_le_mul_of_nonneg_right he' (mul_nonneg mp.le hr.le),
      mul_le_mul_of_nonneg_right hm np.le,np]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hd,mul_le_mul_of_nonneg_right hj ep.le,mul_le_mul_of_nonneg_right h3 hp.le,
    mul_le_mul_of_nonneg_right hm' (mul_nonneg ep.le hp.le),
    mul_le_mul_of_nonneg_right he' (mul_nonneg mp.le hp.le),mul_pos ep hp]

theorem extend_column {α : Type*} (f : α → ℝ) (hn : 0 < n)
    (h : ∀ B : Finset α, B.card = n → c*B.card ≤ ∑ b ∈ B, f b)
    (B : Finset α) (hb : n ≤ B.card) : c*B.card ≤ ∑ b ∈ B, f b := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases he : n = B.card
    · exact h B he.symm
    obtain ⟨b,hb',hmax⟩ := exists_max_image B f (card_pos.mp (by omega))
    have hs := ih _ (erase_ssubset hb') (by rw [card_erase_of_mem hb']; omega)
    have hm : c ≤ f b := by
      have ht := sum_le_card_nsmul (B.erase b) f (f b)
        (fun a ha => hmax a (mem_of_mem_erase ha))
      rw [nsmul_eq_mul,mul_comm] at ht
      exact le_of_mul_le_mul_right (hs.trans ht)
        (by exact_mod_cast (show 0 < (B.erase b).card by rw [card_erase_of_mem hb']; omega))
    rw [← sum_erase_add _ f hb']
    have hc : B.card = (B.erase b).card+1 := by rw [card_erase_of_mem hb']; omega
    rw [hc,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact add_le_add hs hm

theorem dense_defect (hr : 0 < r) (hu : r ≤ 1) :
    ∃ M : ℕ, ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p))
    (G : Subgroup (ZMod p)ˣ) (u : ZMod p → (ZMod p)ˣ),
    G ≠ ⊤ → M ≤ A.card → M ≤ B.card → M ≤ Nat.card G →
    r*Nat.card G ≤ (A.card:ℝ)*B.card →
    r*A.card*B.card ≤ 9000*(defect A B G u:ℝ) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (100000000/r^2)
  have hL' := (div_lt_iff₀ (by positivity : 0 < r^2)).mp hL
  have hL1 : (100000000:ℝ) < L*r := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (show 0 ≤ r-r^2 by nlinarith)]
  have hl : 100000000 < L := by exact_mod_cast (show (100000000:ℝ) < L by nlinarith)
  refine ⟨100*L,?_⟩
  intro p hp A B G u hg ha hb ht hs
  let n := min B.card (Nat.card G / 100)
  have hn : L ≤ n := by unfold n; omega
  have h1 : 100*n ≤ Nat.card G := by unfold n; omega
  have h2 : r*Nat.card G ≤ (A.card:ℝ)*n := by
    unfold n
    rcases le_total B.card (Nat.card G / 100) with h|h
    · rwa [min_eq_left h]
    rw [min_eq_right h]
    have h3 : Nat.card G ≤ A.card*(Nat.card G / 100) := by
      have := Nat.mul_le_mul_right (Nat.card G / 100) (show 200 ≤ A.card by omega)
      omega
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hu).trans (by exact_mod_cast h3)
  have h3 : 100000000 ≤ (A.card:ℝ)*r^2 := hL'.le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show L ≤ A.card by omega)) (sq_nonneg _))
  have h4 : 100000 ≤ (n:ℝ)*r := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (L:ℝ) ≤ n) hr.le
    linarith
  obtain ⟨e,J,he,hj,htj,hw,hd⟩ := dense_numbers hr hu h3 h4 h1 h2
  let f := fun b => (9000:ℝ)*∑ a ∈ A,
    if a+b ≠ 0 ∧ ¬ ∃ x : G, a+b = ↑(u a * x.val) then (1:ℝ) else 0
  have hf (S : Finset (ZMod p)) : 9000*(defect A S G u:ℝ) = ∑ b ∈ S, f b := by
    unfold f defect rowCount exceptions
    rw [← mul_sum,sum_comm]
    simp only [sum_boole,Nat.cast_sum]
  rw [hf]
  apply extend_column f (show 0 < n by omega) _ B (min_le_left _ _)
  intro S hS
  rw [← hf,hS]
  apply hd
  have := explicit_wide A S G u hg (card_pos.mp (by omega)) he (by omega) htj (by rwa [hS])
  exact this
end
end Paley.Raise

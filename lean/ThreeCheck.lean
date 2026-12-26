import PaleyArc
import TwoCheck

open Real Finset
open scoped Classical
namespace Paley.Raise
noncomputable section
variable {m n t p k d : ℕ} {r c ε η : ℝ}

def phaseWeight (k : ℕ) := if k = 2 then (2:ℝ) else sin (π/k)^2

variable [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}

set_option maxHeartbeats 600000 in
theorem sharp_phase (hk : 2 ≤ k) (hχ : χ^k = 1) (A B : Finset (ZMod p)) :
    ∃ c, phaseWeight k * defect A B χ.toUnitHom.ker c ≤ characterGap χ A B := by
  have row (a : ZMod p) : ∃ u : (ZMod p)ˣ,
      phaseWeight k * ((B.filter fun b => a+b ≠ 0 ∧ χ (a+b) ≠ χ u).card:ℝ)
       ≤ (B.card:ℝ) - ‖∑ b ∈ B, χ (a+b)‖ := by
    let S := B.filter fun b => a+b ≠ 0
    let f := fun b => χ (a+b)
    have hs : ∑ b ∈ S, f b = ∑ b ∈ B, χ (a+b) :=
      sum_filter_of_ne (fun b _ hb he => hb (by unfold f; rw [he,χ.map_zero]))
    rw [← hs]
    by_cases hn : S.Nonempty
    · have hh (b) (hb : b ∈ S) := phase_power (by omega : 1 ≤ k) hχ (mem_filter.mp hb).2
      obtain ⟨x,hx,h⟩ : ∃ x ∈ S, phaseWeight k * ((S.filter fun y => f y ≠ f x).card:ℝ)
          ≤ (S.card:ℝ) - ‖∑ b ∈ S, f b‖ := by
        unfold phaseWeight
        split
        next he => subst k; exact two_best S hn f hh
        next => exact phase_best S hn f hk hh
      refine ⟨Units.mk0 (a+x) (mem_filter.mp hx).2,?_⟩
      have hc : (S.card:ℝ) ≤ B.card := Nat.cast_le.mpr (card_filter_le _ _)
      unfold S at h
      rw [filter_filter] at h
      exact h.trans (sub_le_sub hc (le_refl _))
    · refine ⟨1,?_⟩
      have he : S = ∅ := not_nonempty_iff_eq_empty.mp hn
      rw [← filter_filter,show B.filter (fun b => a+b ≠ 0) = ∅ from he,he]
      simp
  choose c hc using row
  refine ⟨c,?_⟩
  have hh (a : ZMod p) : exceptions B χ.toUnitHom.ker c a =
      B.filter fun b => a+b ≠ 0 ∧ χ (a+b) ≠ χ (c a) := by
    unfold exceptions
    ext b
    simp only [mem_filter]
    by_cases ha : a+b = 0
    · simp [ha]
    simp only [ne_eq,phase_coset χ (c a) ha]
  unfold defect rowCount characterGap
  simp_rw [hh,Nat.cast_sum,mul_sum]
  have hi := sum_le_sum (s := A) (fun a _ => hc a)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hi
  exact hi

theorem kernel_order (ho : orderOf χ = k) :
    k * Nat.card χ.toUnitHom.ker ≤ p-1 := by
  let f := χ.toUnitHom
  have hd : k ∣ Nat.card f.range := by
    rw [← ho]
    apply orderOf_dvd_of_pow_eq_one
    apply MulChar.ext
    intro a
    rw [MulChar.pow_apply' _ (Nat.card_pos.ne' : Nat.card f.range ≠ 0),MulChar.one_apply_coe]
    have hh := pow_card_eq_one' (x := (⟨f a, a, rfl⟩ : f.range))
    exact congrArg (fun v : f.range => (v.val:ℂ)) hh
  have h := f.ker.index_mul_card
  rw [Subgroup.index_ker,Nat.card_eq_fintype_card (α := (ZMod p)ˣ),ZMod.card_units] at h
  exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd Nat.card_pos hd)).trans_eq h

omit [Fact p.Prime] in
theorem printed_three (hk : 2 ≤ k) (hc : 0 < c) :
    ∃ M : ℕ, ∀ (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ), orderOf χ = k →
    ∀ A B : Finset (ZMod p), M ≤ A.card → M ≤ B.card → c*p ≤ (A.card:ℝ)*B.card →
      (if k = 2 then (2:ℝ) else sin (π/k)^2)*min ((k:ℝ)*c) 1 / 9000 ≤
      ((A.card:ℝ)*B.card - ∑ a ∈ A, ‖∑ b ∈ B, χ (a+b)‖) / ((A.card:ℝ)*B.card) := by
  let r := min ((k:ℝ)*c) 1
  obtain ⟨M,hM⟩ := dense_defect (show 0 < r by unfold r; positivity) (min_le_right _ _)
  refine ⟨2*k*(M+1),?_⟩
  intro p hp χ ho A B ha hb hs
  have hχ : χ^k = 1 := by rw [← ho,pow_orderOf_eq_one]
  have hn : χ ≠ 1 := by intro h; rw [h,orderOf_one] at ho; omega
  obtain ⟨_,ht⟩ := phase_kernel (by omega : 1 ≤ k) hχ hn
  have hap : A.card ≤ p := (card_le_univ _).trans_eq (ZMod.card p)
  have hm : M+1 ≤ Nat.card χ.toUnitHom.ker :=
    Nat.le_of_mul_le_mul_left (ha.trans (hap.trans ht)) (by positivity)
  have hl : M+1 ≤ 2*k*(M+1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hg : χ.toUnitHom.ker ≠ ⊤ := by
    intro he
    apply hn
    apply MulChar.ext
    intro a
    rw [MulChar.one_apply_coe]
    have hh := MonoidHom.ker_eq_top_iff.mp he
    exact congrArg Units.val (DFunLike.congr_fun hh a)
  have h1 : r * Nat.card χ.toUnitHom.ker ≤ (A.card:ℝ)*B.card := by
    apply le_trans _ hs
    have hk' : (k:ℝ)*Nat.card χ.toUnitHom.ker ≤ p := by
      exact_mod_cast ((kernel_order ho).trans (Nat.sub_le _ _))
    have hr : r ≤ (k:ℝ)*c := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (Nat.card χ.toUnitHom.ker)),
      mul_le_mul_of_nonneg_left hk' hc.le]
  obtain ⟨u,hu⟩ := sharp_phase hk hχ A B
  have hd := hM p A B _ u hg (by omega) (by omega) (by omega) h1
  have hw : 0 ≤ phaseWeight k := by unfold phaseWeight; split <;> positivity
  have hA : 0 < A.card := by omega
  have hB : 0 < B.card := by omega
  change phaseWeight k*r/9000 ≤ characterGap χ A B / _
  rw [le_div_iff₀ (by positivity)]
  linarith only [hu,mul_le_mul_of_nonneg_left hd hw]
end
end Paley.Raise

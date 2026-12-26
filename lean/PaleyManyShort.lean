import PaleyManyRecurrence

/-! The exact short list in Section 3 for any number of variables. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

abbrev Full (d J e : ℕ) := Fin J × Tail d e
abbrev interior (u : Full d J e) := 0 < u.1.val ∧ ∀ i, 0 < (u.2 i).val
abbrev Idx (d J e : ℕ) := {u : Full d J e // ¬ interior u}
def basic (p t : ℕ) [Fact p.Prime] (u : Idx d J e) :=
  generator p t J u.val.1.val (coords u.val.2)

theorem count (hJ : 0 < J) :
    Fintype.card (Idx d J e) = e^d+(J-1)*(e^d-(e-1)^d) := by
  let f : {u : Full d J e // interior u} ≃ Fin (J-1) × Tail d (e-1) :=
    Equiv.subtypeProdEquivProd.trans ((Short.positiveEquiv J).prodCongr
      (Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight fun _ => Short.positiveEquiv e)))
  rw [Fintype.card_subtype_compl,Fintype.card_congr f]
  simp only [Full,Tail,Growing.Box,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  have := Nat.mul_le_mul_left (J-1) (Nat.pow_le_pow_left (Nat.sub_le e 1) d)
  rw [Nat.mul_sub_left_distrib]
  have ht : J*e^d = e^d+(J-1)*e^d := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel hJ]
    ring
  omega

theorem bump_le (a : V d) (S : Finset (Fin d)) (i : Fin d) :
    bump a S i ≤ bump a univ i := by
  simp only [bump,mem_univ,ite_true]; split <;> omega

theorem bump_lt (a : V d) {S : Finset (Fin d)} (h : S ≠ univ) :
    wt (bump a S) < wt (bump a univ) := by
  obtain ⟨i,hi,hni⟩ := exists_of_ssubset (ssubset_iff_of_subset (subset_univ S) |>.mpr
    (by by_contra! hh; exact h (Subset.antisymm (subset_univ _) hh)))
  exact sum_lt_sum (fun j _ => bump_le a S j) ⟨i,hi,by simp [bump,hni]⟩

theorem eliminate (ht : 0 < t) (hp : J ≤ p) (hn : n < J) (h0 : 0 < n)
    (a : V d) (W : Submodule (ZMod p)[X] (Values p d))
    (h : ∀ k ≤ n, ∀ S, S ≠ univ → generator p t J k (bump a S) ∈ W) :
    generator p t J n (bump a univ) ∈ W := by
  let f (x : Steps d) := scalar p t x • generator p t J x.1.2 (bump a x.2)
  have hh : ∑ x ∈ steps d n, f x = 0 := step_sum ht hn a
  have hm : top d n ∈ steps d n := by simp [top,steps,mem_antidiagonal]
  rw [← sum_erase_add _ _ hm] at hh
  have ha : f (top d n) ∈ W := by
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hh)]
    apply W.neg_mem
    apply W.sum_mem
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have he := mem_antidiagonal.mp (mem_product.mp hx).1
    by_cases hs : x.2 = univ
    · have h1 : x.1.1 ≠ 0 := by
        intro hz
        apply hne
        exact Prod.ext (Prod.ext hz (by change x.1.2 = n; omega)) hs
      simp [f,scalar,hs,rest_full,h1]
    exact W.smul_mem _ (h _ (by omega) _ hs)
  have he : scalar p t (top d n) = n := by simp [scalar,top,rest_full]
  unfold f at ha
  rw [he] at ha
  have hu : IsUnit (n : (ZMod p)[X]) := by
    have hne : (n : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt h0 (hn.trans_le hp)
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hne).map (C : ZMod p →+* (ZMod p)[X])
  obtain ⟨u,hu⟩ := hu
  rw [← hu] at ha
  simpa only [top,smul_smul,Units.inv_mul,one_smul] using W.smul_mem (↑u⁻¹ : (ZMod p)[X]) ha

theorem short_span (ht : 0 < t) (hp : J ≤ p) (hn : n < J)
    (a : V d) (he : ∀ i, a i < e) :
    generator p t J n a ∈ Submodule.span (ZMod p)[X]
      (Set.range (basic (d := d) (J := J) (e := e) p t)) := by
  generalize hs : wt a = m
  induction m using Nat.strong_induction_on generalizing n a with
  | h m ih =>
    by_cases h : 0 < n ∧ ∀ i, 0 < a i
    · let b := fun i => a i - 1
      have hb : bump b univ = a := by
        funext i; simp [bump,b,Nat.sub_add_cancel (h.2 i)]
      rw [← hb]
      apply eliminate ht hp hn h.1
      intro k hk S hS
      have hw := bump_lt b hS
      rw [hb,hs] at hw
      apply ih _ hw (hk.trans_lt hn) _ _ rfl
      intro i
      exact (bump_le b S i).trans_lt (by rw [hb]; exact he i)
    exact Submodule.subset_span ⟨⟨(⟨n,hn⟩,fun i => ⟨a i,he i⟩),h⟩,rfl⟩

end
end Paley.Raise

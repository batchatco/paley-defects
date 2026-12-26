import PaleyRecurrence

/-! The short generating list over F_p[T] with all degree bounds preserved. -/
namespace Paley
open Polynomial Finset
namespace Short
abbrev Full (J e : ℕ) := Fin J × Fin e × Fin e
abbrev interior {J e : ℕ} (u : Full J e) :=
  0 < u.1.val ∧ 0 < u.2.1.val ∧ 0 < u.2.2.val
abbrev Idx (J e : ℕ) := {u : Full J e // ¬ interior u}

def positiveEquiv (n : ℕ) : {i : Fin n // 0 < i.val} ≃ Fin (n-1) where
  toFun i := ⟨i.val.val-1,by have := i.property; omega⟩
  invFun i := ⟨⟨i.val+1,by omega⟩,by simp⟩
  left_inv i := by
    apply Subtype.ext; apply Fin.ext
    dsimp; have := i.property; omega
  right_inv i := by apply Fin.ext; simp

theorem count {J e : ℕ} (hJ : 0 < J) :
    Fintype.card (Idx J e) = e^2+(J-1)*(e^2-(e-1)^2) := by
  let f : {u : Full J e // interior u} ≃ Fin (J-1) × Fin (e-1) × Fin (e-1) :=
    Equiv.subtypeProdEquivProd.trans ((positiveEquiv J).prodCongr
      (Equiv.subtypeProdEquivProd.trans ((positiveEquiv e).prodCongr (positiveEquiv e))))
  rw [Fintype.card_subtype_compl, Fintype.card_congr f]
  simp only [Full,Fintype.card_prod,Fintype.card_fin,← sq]
  have h := Nat.mul_le_mul_left (J-1) (Nat.pow_le_pow_left (Nat.sub_le e 1) 2)
  rw [Nat.mul_sub_left_distrib]
  have ht : J*e^2 = e^2+(J-1)*e^2 := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel hJ]
    ring
  omega

variable {p J e t n i k : ℕ} [Fact p.Prime]
abbrev Labels (p : ℕ) := Fin 2 → ZMod p
noncomputable def gen (t J n i k : ℕ) (v : Labels p) : (ZMod p)[X] :=
  C (v 0^i * v 1^k) * Rec.W t J n (X+C (v 0)) (X+C (v 1))

noncomputable def basic (t : ℕ) (u : Idx J e) : Labels p → (ZMod p)[X] :=
  gen t J u.val.1 u.val.2.1 u.val.2.2

theorem step (ht : 0 < t) (hn : n < J) (i k : ℕ) :
    let G := @gen p _ t J
    (↑(n+1) : (ZMod p)[X]) • G (n+1) (i+1) (k+1) =
    ((t : (ZMod p)[X])+n) • ((2*X : (ZMod p)[X]) • G n i k +
      G n (i+1) k + G n i (k+1)) -
    (2*(t : (ZMod p)[X])+↑(n-1)) • (if n = 0 then 0 else G (n-1) i k) -
    (↑(n+1) : (ZMod p)[X]) •
      ((X : (ZMod p)[X])^2 • G (n+1) i k + (X : (ZMod p)[X]) • G (n+1) (i+1) k + (X : (ZMod p)[X]) • G (n+1) i (k+1)) := by
  intro G
  funext v
  have h := Rec.recurrence ht hn (X + C (v 0)) (X + C (v 1))
  dsimp only [G,gen,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  simp only [map_mul,map_pow,pow_succ (v 0),pow_succ (v 1)]
  by_cases hz : n = 0
  · simp only [hz,ite_true,Pi.zero_apply] at h ⊢
    linear_combination C (v 0)^i * C (v 1)^k * h
  · simp only [hz,ite_false,gen,map_mul,map_pow] at h ⊢
    linear_combination C (v 0)^i * C (v 1)^k * h

theorem in_span (ht : 0 < t) (hp : J ≤ p) (hn : n < J) (hi : i < e) (hk : k < e) :
    gen t J n i k ∈ Submodule.span (ZMod p)[X]
      (Set.range (basic (J := J) (e := e) (p := p) t)) := by
  let S := Submodule.span (ZMod p)[X] (Set.range (basic (J := J) (e := e) (p := p) t))
  change _ ∈ S
  generalize hsum : n+i+k = m
  induction m using Nat.strong_induction_on generalizing n i k with
  | h m ih =>
    by_cases hz : 0 < n ∧ 0 < i ∧ 0 < k
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.1.ne'
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.2.1.ne'
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.2.2.ne'
      have hunit : IsUnit (↑(n+1) : (ZMod p)[X]) := by
        have hne : ((n+1 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne,ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hne).map
          (C : ZMod p →+* (ZMod p)[X])
      have hsmall (l a b : ℕ) (hl : l < J) (ha : a < e) (hb : b < e)
          (hs : l+a+b < m) : gen t J l a b ∈ S := ih _ hs hl ha hb rfl
      have hmem : (↑(n+1) : (ZMod p)[X]) • gen t J (n+1) (i+1) (k+1) ∈ S := by
        rw [step ht (by omega : n < J) i k]
        apply S.sub_mem
        · apply S.sub_mem
          · apply S.smul_mem
            refine S.add_mem (S.add_mem (S.smul_mem _ ?_) ?_) ?_
            all_goals apply hsmall <;> omega
          · apply S.smul_mem
            split
            · exact S.zero_mem
            · apply hsmall <;> omega
        · apply S.smul_mem
          refine S.add_mem (S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_)) (S.smul_mem _ ?_)
          all_goals apply hsmall <;> omega
      obtain ⟨u,hu⟩ := hunit
      rw [← hu] at hmem
      have h := S.smul_mem (↑u⁻¹ : (ZMod p)[X]) hmem
      simpa only [smul_smul,Units.inv_mul,one_smul] using h
    · exact Submodule.subset_span ⟨⟨(⟨n,hn⟩,⟨i,hi⟩,⟨k,hk⟩),hz⟩,rfl⟩
end Short
end Paley

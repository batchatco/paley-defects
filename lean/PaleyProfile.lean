import PaleyLine

/-! The small integer box supplies a genuine two-index relation. This
connects remainder vanishing to the early-slice Wronskian test. -/
namespace Paley.Growing
open Finset Polynomial
noncomputable section
variable {p b s q l P M N A : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
  {I σ V : Type*} [Fintype σ] [DecidableEq σ] [AddCommGroup V] [Module (ZMod p) V]

abbrev Coeff (p : ℕ) [Fact p.Prime] (V I : Type*) [AddCommGroup V] [Module (ZMod p) V] :=
  ℕ → I → V →ₗ[ZMod p] (ZMod p)[X]

abbrev Layers (p P : ℕ) (σ : Type*) := ℕ → Fin (P+1) → MvPolynomial σ (ZMod p)

def multi (p s : ℕ) [Fact p.Prime] (y : σ → ℕ) : (ZMod p)[X] :=
  ∏ j, (↑(s.choose (y j)) : (ZMod p)[X])

/-- The layer is expressed after eliminating the first index. The remaining
indices y have total weight |y|. -/
structure Profile (C' : Coeff p V I) (α : I → σ → ℕ) (x : V)
    (s q b : ℕ) (f : Layers p P σ) : Prop where
  cover : ∀ y : σ → ℕ, (∑ t, y t) ≤ q → ∃ i, α i = y
  above : ∀ a i, q < a + ∑ t, α i t → C' a i x = 0
  normalized : ∀ a i, a + ∑ t, α i t ≤ q →
    C' a i x = multi p s (α i) * (↑(s.choose a) *
      layerValue (f (a + ∑ t, α i t)) (α i))
  degree : ∀ d t j, (f d t).degreeOf j ≤ b

variable {C' : Coeff p V I} {α : I → σ → ℕ} {x : V} {f : Layers p P σ}

def other (p s : ℕ) [Fact p.Prime] (d : σ) (β : σ → ℕ) : (ZMod p)[X] :=
  ∏ t ∈ univ.erase d, (↑(s.choose (β t)) : (ZMod p)[X])

theorem multi_shift (d : σ) (β : σ → ℕ) (j : ℕ) :
    multi p s (shift d β j) = other p s d β * (s.choose j : (ZMod p)[X]) := by
  rw [multi,← prod_erase_mul univ _ (mem_univ d)]
  congr 1
  · exact prod_congr rfl (fun t ht => by rw [shift,ite_eq_right (mem_erase.mp ht).1])
  · simp [shift]

theorem Profile.line_eq (h : Profile C' α x s q b f) (hl : q ≤ l)
    (d : σ) (β : σ → ℕ) {j : ℕ} (hj : rest d β+j ≤ q)
    {i : I} (hi : α i = shift d β j) (u : ZMod p) :
    foldAt C' l (node u) i x = other p s d β *
      clearedRow s (q-rest d β) (l-(q-rest d β))
        (fun a => indexPoly d β (f (q-a))) u j := by
  rw [foldAt_apply]
  have he : ∑ t, α i t = rest d β + j := by rw [hi,shift_sum]
  rw [← sum_subset (range_mono (by omega : q-rest d β-j+1 ≤ l+1)) (by
    intro a _ ha
    rw [mem_range] at ha
    rw [h.above _ _ (by omega),mul_zero])]
  rw [← sum_range_reflect]
  simp only [clearedRow,indexSum,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [mem_range] at ha
  rw [Nat.add_sub_cancel,h.normalized _ _ (by omega),he,
    show q-rest d β-j-a+(rest d β+j) = q-a by omega,hi,multi_shift,index_eval,
    show l-(q-rest d β-j-a) = l-(q-rest d β)+j+a by omega,
    pow_add _ (l-(q-rest d β)+j),node]
  ring

theorem rest_bound (d : σ) {β : σ → ℕ} (hβ : ∀ t, β t ≤ b) :
    rest d β + b ≤ Fintype.card σ*b := by
  have h := sum_le_sum (s := univ.erase d) (fun t _ => hβ t)
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ d),card_univ] at h
  have hc := Fintype.card_pos_iff.mpr (show Nonempty σ from ⟨d⟩)
  unfold rest
  exact (Nat.add_le_add_right h b).trans_eq (by
    rw [← Nat.succ_mul,show (Fintype.card σ - 1).succ = Fintype.card σ by omega])

theorem Profile.vanish (h : Profile C' α x s q b f) (hl : q ≤ l)
    (hq : Fintype.card σ*b ≤ q) (hs : q ≤ s) (hp : s+N < p)
    (hm : M ≤ p) (hroom : l-q + Fintype.card σ*b + 2*N ≤ M)
    (hP : P+b < p) (ha : A ≤ b) (hroot : (A+1)*(P+A) < (B.card-A)*(N-A))
    (hr : ∀ i, remAt C' B M l i x = 0)
    (d : σ) {β : σ → ℕ} (hβ : ∀ t, β t ≤ b) {a : ℕ} (ha' : a ≤ A) :
    layerValue (f q) (shift d β (q-rest d β-a)) = 0 := by
  let G := fun k => indexPoly d β (f (q-k))
  have hb := rest_bound d hβ
  have hunit : IsUnit (other p s d β) := by
    unfold other
    generalize univ.erase d = S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert t S ht ih =>
      rw [prod_insert ht]
      exact (unit_choose (by omega : s < p) ((hβ t).trans (by omega))).mul ih
  by_contra hn
  have hn' : (G 0).eval (↑(q-rest d β-a) : (ZMod p)[X]) ≠ 0 := by
    unfold G
    rw [index_eval,Nat.sub_zero]
    exact hn
  have hL : Layer B s (q-rest d β) b P N M (l-(q-rest d β)) G := by
    refine ⟨fun he => hn' (by rw [he,eval_zero]),by omega,by omega,hp,
      fun k _ => index_degree d β (fun t => h.degree _ t d),?_,by omega,?_⟩
    · intro k _ j _
      unfold G
      rw [index_eval]
      exact layer_degree _ _
    · intro u hu j hj
      have hj' : rest d β+j ≤ q := by omega
      obtain ⟨i,hi⟩ := h.cover (shift d β j) (by rw [shift_sum]; exact hj')
      have hv := rem_congr C' (l := l) hu hm i x
      rw [hr i,sub_zero,h.line_eq hl d β hj' hi] at hv
      exact hunit.dvd_mul_left.mp hv
  exact hn' (early_exclusion hL hP ha hroot (Nat.sub_le _ _) (by omega))
end
end Paley.Growing

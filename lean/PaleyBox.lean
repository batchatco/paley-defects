import PaleyBoxSlice
import PaleyBoxMean

/-! Expansion of a nonempty finite set by an integer box, in every positive dimension. -/
namespace Paley.Box
open Finset
abbrev Vec (d : ℕ) := Fin d → ℕ
variable {d : ℕ}

def expand (S : Finset (Vec d)) (l : Vec d) : Finset (Vec d) :=
  S.biUnion fun x => Fintype.piFinset fun i => Icc (x i) (x i + l i)

theorem mem_expand {S : Finset (Vec d)} {l z : Vec d} :
    z ∈ expand S l ↔ ∃ x ∈ S, ∀ i, x i ≤ z i ∧ z i ≤ x i + l i := by
  simp only [expand,mem_biUnion,Fintype.mem_piFinset,mem_Icc]

def heads (S : Finset (Vec (d+1))) := S.image fun x => x 0

def tail (x : Vec (d+1)) : Vec d := fun i => x i.succ

def fiber (S : Finset (Vec (d+1))) (i : ℕ) :=
  (S.filter (fun x => x 0 = i)).image tail

theorem fiber_ne (S : Finset (Vec (d+1))) {i : ℕ} (hi : i ∈ heads S) :
    (fiber S i).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact ⟨tail x,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩

theorem sum_fibers (S : Finset (Vec (d+1))) :
    ∑ i ∈ heads S, (fiber S i).card = S.card := by
  have h (i : ℕ) : (fiber S i).card = (S.filter (fun x => x 0 = i)).card := by
    apply card_image_of_injOn
    intro x hx y hy he
    funext j
    refine Fin.cases ?_ (fun u => congrFun he u) j
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  simp_rw [h]
  rw [sum_card_fiberwise_eq_card_filter S (heads S) (fun x => x 0),
    heads, filter_true_of_mem (fun x hx => mem_image_of_mem (fun z : Vec (d+1) => z 0) hx)]

theorem step (S : Finset (Vec (d+1))) (l : Vec (d+1)) {t : ℕ} (ht : t ∈ heads S) :
    (∑ i ∈ heads S, (expand (fiber S i) (tail l)).card) +
    l 0 * (expand (fiber S t) (tail l)).card ≤ (expand S l).card := by
  let T := (expand S l).image (fun x => (x 0,tail x))
  refine le_trans (slice_bound ht (fun i => expand (fiber S i) (tail l)) T ?_) card_image_le
  intro i _ j hij hji y hy
  obtain ⟨v,hv,hvy⟩ := mem_expand.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hx,hxi⟩ := mem_filter.mp hx
  let z : Vec (d+1) := Fin.cons j y
  have hz : tail z = y := by funext a; simp [z,tail]
  refine mem_image.mpr ⟨z,mem_expand.mpr ⟨x,hx,?_⟩,Prod.ext (by simp [z]) hz⟩
  intro a
  refine Fin.cases ?_ (fun u => ?_) a
  · simpa [z,hxi] using And.intro hij hji
  · simpa [z,tail] using hvy u

theorem one (S : Finset (Vec 1)) (hS : S.Nonempty) (l : Vec 1) :
    S.card + l 0 ≤ (expand S l).card := by
  obtain ⟨x,hx⟩ := hS
  have h := step S l (t := x 0) (mem_image_of_mem (fun z : Vec 1 => z 0) hx)
  have hf (i : ℕ) : fiber S i ⊆ expand (fiber S i) (tail l) := by
    intro y hy
    exact mem_expand.mpr ⟨y,hy,fun j => ⟨le_rfl,Nat.le_add_right _ _⟩⟩
  refine le_trans (Nat.add_le_add ?_ ?_) h
  · rw [← sum_fibers S]
    exact sum_le_sum fun i _ => card_le_card (hf i)
  · exact Nat.le_mul_of_pos_right _ (card_pos.mpr ((fiber_ne S
      (mem_image_of_mem (fun z : Vec 1 => z 0) hx)).mono (hf _)))


/-- The lengths in the product are the increments, so the number of
points of a coordinate interval is one more than its length. -/
theorem lattice_box (d : ℕ) (hd : 0 < d) (S : Finset (Vec d)) (hS : S.Nonempty)
    (l : Vec d) (hl : ∀ i, 0 < l i) :
    (root d S.card + root d (∏ i, (l i : ℝ)))^d ≤ ((expand S l).card : ℝ) := by
  induction d,hd using Nat.le_induction with
  | base =>
    simpa [root] using (show (S.card : ℝ) + l 0 ≤ (expand S l).card by exact_mod_cast one S hS l)
  | succ d hd ih =>
    obtain ⟨t,ht,hmax⟩ := exists_max_image (heads S) (fun i => (fiber S i).card)
      (hS.image (fun x : Vec (d+1) => x 0))
    let b := ∏ i, (tail l i : ℝ)
    let m : ℝ := (fiber S t).card
    let C := (root d m + root d b)^d
    let f (i : ℕ) : ℝ := (expand (fiber S i) (tail l)).card
    have hb : 0 < b := prod_pos fun i _ => Nat.cast_pos.mpr (hl i.succ)
    have hc : 0 < root d b := Real.rpow_pos_of_pos hb _
    have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr (fiber_ne S ht))
    have hsingle (i : ℕ) (hi : i ∈ heads S) :
        (root d (fiber S i).card + root d b)^d ≤ f i :=
      ih (fiber S i) (fiber_ne S hi) (tail l) (fun a => hl a.succ)
    have hsum : (S.card : ℝ)/m * C ≤ ∑ i ∈ heads S, f i := by
      rw [← sum_fibers S, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      apply sum_le_sum
      intro i hi
      have hi' : ((fiber S i).card : ℝ) ≤ m := Nat.cast_le.mpr (hmax i hi)
      rw [← div_eq_mul_inv]
      exact (fraction (Nat.ne_of_gt hd) (Nat.cast_nonneg _) hi' hm hc).trans (hsingle i hi)
    rw [Fin.prod_univ_succ]
    refine le_trans (mean (Nat.ne_of_gt hd) hm (Nat.cast_nonneg _) hb (Nat.cast_nonneg (l 0))) ?_
    rw [add_mul]
    refine le_trans (add_le_add hsum
      (mul_le_mul_of_nonneg_left (hsingle t ht) (Nat.cast_nonneg _))) ?_
    unfold f
    exact_mod_cast step S l ht

theorem lattice_box_root (hd : 0 < d) (S : Finset (Vec d)) (hS : S.Nonempty)
    (l : Vec d) (hl : ∀ i, 0 < l i) :
    root d S.card + root d (∏ i, (l i : ℝ)) ≤ root d (expand S l).card := by
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hd) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (Nat.ne_of_gt hd)]
  exact lattice_box d hd S hS l hl


def sides (d r h : ℕ) : Vec (d+1) := Fin.cons r (fun _ => h)

/-- The counting implication used in (14). The two cardinality
hypotheses are the inputs required from the polynomial argument. -/
theorem enlargement_count {S : Finset (Vec (d+1))} {r h u : ℕ} {a : ℝ}
    (hr : 0 < r) (hh : 0 < h) (ha : 0 < a) (hs : a ≤ S.card)
    (hu : (expand S (sides d r h)).card ≤ u) :
    root (d+1) a + root (d+1) ((r : ℝ) * (h : ℝ)^d) ≤ root (d+1) u := by
  have hl (i : Fin (d+1)) : 0 < sides d r h i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [sides] using hr
    · simpa [sides] using hh
  have hn : S.Nonempty := card_pos.mp (Nat.cast_pos.mp (ha.trans_le hs))
  have H := lattice_box_root (Nat.succ_pos d) S hn (sides d r h) hl
  rw [Fin.prod_univ_succ] at H
  simp only [sides, Fin.cons_zero, Fin.cons_succ, prod_const, card_univ, Fintype.card_fin] at H
  refine le_trans (add_le_add_left ?_ _) (H.trans ?_)
  · exact Real.rpow_le_rpow ha.le hs (by positivity)
  · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hu) (by positivity)

end Paley.Box

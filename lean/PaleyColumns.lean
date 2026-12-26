import PaleyQuadratic
import Mathlib.Data.Finset.Option

/-! The signed decomposition of a column of the square in Section 10.
The index none denotes infinity. All sums in this file are integral. -/
namespace Paley.Frame
open Finset
variable {p : ℕ} [Fact p.Prime]
abbrev Index (p : ℕ) := Option (ZMod p)

noncomputable def entry : Index p → Index p → ℤ
  | none, none => 0
  | none, some _ | some _, none => 1
  | some i, some j => quadraticChar (ZMod p) (i-j)

theorem entry_symm (hp : p % 4 = 1) (i j : Index p) : entry i j = entry j i := by
  cases i <;> cases j <;> try rfl
  rename_i a b
  have h : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  simp only [entry]
  rw [show a-b = -1*(b-a) by ring, map_mul, quadraticChar_neg_one h, ZMod.card,
    ZMod.χ₄_nat_one_mod_four hp, one_mul]

theorem entry_cases (i j : Index p) :
    entry i j = 1 ∨ entry i j = -1 ∨ (entry i j = 0 ∧ i = j) := by
  cases i <;> cases j <;> simp [entry]
  rename_i i j
  by_cases h : i = j
  · simp [h]
  exact (quadraticChar_dichotomy (sub_ne_zero.mpr h)).imp_right Or.inl

theorem entry_bound (i j : Index p) : |entry i j| ≤ 1 := by
  rcases entry_cases i j with h|h|⟨h,_⟩ <;> simp [h]

noncomputable def column (Ω : Finset (Index p)) (k i : Index p) : ℤ :=
  ∑ j ∈ Ω, entry i j * entry j k

noncomputable def mass (Ω : Finset (Index p)) (k : Index p) : ℤ :=
  ∑ i ∈ Ω, |column Ω k i|

theorem column_bound (Ω : Finset (Index p)) (k i : Index p) :
    |column Ω k i| ≤ (Ω.card : ℤ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_card_nsmul Ω (fun j => |entry i j * entry j k|) (1 : ℤ)
    (fun j _ => by
      rw [abs_mul]
      simpa using mul_le_mul (entry_bound i j) (entry_bound j k) (abs_nonneg _) zero_le_one)

theorem mass_bound (Ω : Finset (Index p)) (k : Index p) :
    mass Ω k ≤ (Ω.card : ℤ)^2 := by
  simpa [mass,sq] using sum_le_card_nsmul Ω (fun i => |column Ω k i|) (Ω.card : ℤ)
    (fun i _ => column_bound Ω k i)

omit [Fact p.Prime] in
theorem finite_size (Ω : Finset (Index p)) :
    Ω.eraseNone.card ≤ Ω.card ∧ Ω.card ≤ Ω.eraseNone.card + 1 := by
  rw [← card_map Function.Embedding.some, map_some_eraseNone]
  by_cases h : none ∈ Ω
  · rw [card_erase_add_one h]
    exact ⟨card_le_card (erase_subset _ _),le_rfl⟩
  simp [erase_eq_of_notMem h]

omit [Fact p.Prime] in
theorem split_abs (Ω : Finset (Index p)) (f : Index p → ℤ) (c : ℤ)
    (hc : 0 ≤ c) (hf : |f none| ≤ c) :
    |∑ i ∈ Ω, f i| ≤ |∑ i ∈ Ω.eraseNone, f (some i)| + c := by
  have eq : ∑ i ∈ Ω.eraseNone, f (some i) = ∑ i ∈ Ω.erase none, f i := by
    rw [← map_some_eraseNone,sum_map]; rfl
  rw [eq]
  by_cases h : none ∈ Ω
  · rw [← sum_erase_add Ω f h]
    exact (abs_add_le _ _).trans (by gcongr)
  rw [erase_eq_of_notMem h]
  exact le_add_of_nonneg_right hc

noncomputable def part (A : Finset (ZMod p)) (k : Index p) (s : ℤ) :=
  A.filter fun j => entry (some j) k = s

theorem part_sizes (A : Finset (ZMod p)) (k : Index p) :
    A.card ≤ (part A k 1).card + (part A k (-1)).card + 1 ∧
    (part A k 1).card + (part A k (-1)).card ≤ A.card := by
  let U := part A k 1
  let V := part A k (-1)
  have hd : Disjoint U V := by
    simp only [disjoint_left,U,V,part,mem_filter]
    rintro i ⟨_,h⟩ ⟨_,g⟩; omega
  rw [← card_union_of_disjoint hd]
  refine ⟨?_,card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))⟩
  cases k with
  | none =>
    have hs : A ⊆ U ∪ V := fun a ha => mem_union_left _ (mem_filter.mpr ⟨ha,rfl⟩)
    exact (card_le_card hs).trans (by omega)
  | some k =>
    apply le_trans _ (card_insert_le k (U ∪ V))
    apply card_le_card
    intro a ha
    rcases entry_cases (some a) (some k) with h|h|⟨_,h⟩
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨ha,h⟩))
    · exact mem_insert.mpr (Or.inl (Option.some.inj h))

theorem split_sum (A : Finset (ZMod p)) (k : Index p) (i : ZMod p) :
    ∑ j ∈ A, entry (some i) (some j)*entry (some j) k =
      (∑ j ∈ part A k 1, quadraticChar (ZMod p) (i-j)) -
      (∑ j ∈ part A k (-1), quadraticChar (ZMod p) (i-j)) := by
  unfold part
  rw [sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases entry_cases (some j) k with h|h|⟨h,_⟩ <;> rw [h] <;> simp [entry]

theorem mass_split (Ω : Finset (Index p)) (k : Index p) :
    let A := Ω.eraseNone
    mass Ω k + diffGap A (part A k 1) + diffGap A (part A k (-1)) ≤
      (Ω.card : ℤ)^2 + 2*Ω.card := by
  let A := Ω.eraseNone
  have hs := split_abs Ω (fun i => |column Ω k i|) Ω.card (by positivity)
    (by rw [abs_abs]; exact column_bound Ω k none)
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at hs
  have hr (i : ZMod p) :
      |column Ω k (some i)| ≤
      |∑ j ∈ part A k 1, quadraticChar (ZMod p) (i-j)| +
      |∑ j ∈ part A k (-1), quadraticChar (ZMod p) (i-j)| + 1 := by
    have h := split_abs Ω (fun j => entry (some i) j * entry j k) 1 zero_le_one
      (by simpa [entry] using entry_bound none k)
    rw [split_sum] at h
    exact h.trans (add_le_add_left (abs_sub _ _) _)
  have hsum := sum_le_sum (s := A) (fun i _ => hr i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hsum
  have hmn : (A.card : ℤ) ≤ Ω.card := by exact_mod_cast (finite_size Ω).1
  have hb : ((part A k 1).card : ℤ) + (part A k (-1)).card ≤ A.card := by
    exact_mod_cast (part_sizes A k).2
  have hc := mul_le_mul hmn (hb.trans hmn) (by positivity) (by positivity)
  change mass Ω k + diffGap A _ + diffGap A _ ≤ _
  unfold mass diffGap
  change (∑ i ∈ Ω, |column Ω k i|) ≤ (∑ i ∈ A, |column Ω k (some i)|) + _ at hs
  linarith only [hc,hmn,hs,hsum]
end Paley.Frame

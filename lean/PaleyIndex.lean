import PaleyJets
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Prime.Factorial

/-! Index interpolation in the descent. Finite differences work directly
in the coefficient ring, so no field structure on a truncated local ring
is assumed. -/
namespace Paley
open Polynomial Finset
variable {R : Type*} [CommRing R] {s q j a N b p : ℕ}

/-- Initial consecutive values control divisibility at all natural indices. -/
theorem propagate (f : R[X]) (v : R) {d : ℕ} (hd : f.natDegree ≤ d)
    (hi : ∀ j : ℕ, j ≤ d → v ∣ f.eval (j : R)) :
    ∀ j : ℕ, v ∣ f.eval (j : R) := by
  induction d generalizing f with
  | zero =>
    have h := hi 0 le_rfl
    intro j
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd), eval_C] at h ⊢
    exact h
  | succ d ih =>
    by_cases hf : f = 0
    · simp [hf]
    let g := taylor 1 f - f
    have hg : g.natDegree ≤ d := by
      by_cases h : g = 0
      · simp [h]
      exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr
        ((degree_sub_lt_right (degree_taylor f 1) hf (leadingCoeff_taylor _ _)).trans_le
          (natDegree_le_iff_degree_le.mp hd)))
    have hg' (i : ℕ) : g.eval (i : R) = f.eval ↑(i+1) - f.eval (i : R) := by
      simp [g,taylor_eval]
    have h := ih g hg (fun i hi' => by
      rw [hg']; exact dvd_sub (hi _ (by omega)) (hi _ (by omega)))
    intro j
    induction j with
    | zero => exact hi _ (by omega)
    | succ j hj =>
      have ht := h j
      rw [hg'] at ht
      simpa only [sub_add_cancel] using dvd_add ht hj

/-- Equation (8), denominators cleared. -/
theorem falling_ratio {k : ℕ} (hk : k ≤ s) (ha : a ≤ k) (hn : a ≤ N) :
    (s+N).choose k * k.descFactorial a * (s+N-k).descFactorial (N-a) =
      s.choose (k-a) * (s+N).descFactorial N := by
  have h1 := Nat.factorial_mul_descFactorial ha
  have h2 := Nat.factorial_mul_descFactorial (show N-a ≤ s+N-k by omega)
  rw [show s+N-k-(N-a) = s-(k-a) by omega] at h2
  have h3 := Nat.factorial_mul_descFactorial (show N ≤ s+N by omega)
  rw [Nat.add_sub_cancel] at h3
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos (k-a))
    (Nat.factorial_pos (s-(k-a))))
  calc
    _ = (s+N).choose k * ((k-a).factorial * k.descFactorial a) *
        ((s-(k-a)).factorial * (s+N-k).descFactorial (N-a)) := by ring
    _ = (s+N).factorial := by rw [h1,h2,Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = _ := by
      rw [← h3, ← Nat.choose_mul_factorial_mul_factorial (show k-a ≤ s by omega)]
      ring

noncomputable def ratioPoly (R : Type*) [CommRing R] (s q N a : ℕ) : R[X] :=
  (descPochhammer R a).comp ((q : R[X]) - X) *
    (descPochhammer R (N-a)).comp ((↑(s+N) : R[X]) - ((q : R[X]) - X))

theorem ratio_eval (hs : q ≤ s) (hj : j ≤ q) (ha : a ≤ N) :
    (↑((s+N).choose (q-j)) : R) * (ratioPoly R s q N a).eval (j : R) =
      if a ≤ q-j then (↑(s.choose (q-j-a)) : R) * ↑((s+N).descFactorial N) else 0 := by
  simp only [ratioPoly,eval_mul,eval_comp,eval_sub,eval_natCast,eval_X,← Nat.cast_sub hj,
    ← Nat.cast_sub (show q-j ≤ s+N by omega),descPochhammer_eval_eq_descFactorial]
  split
  next h =>
    rw [← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,
      falling_ratio (by omega) h ha]
  next h => simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]

variable [IsDomain R]
theorem ratio_degree (ha : a ≤ N) : (ratioPoly R s q N a).natDegree ≤ N := by
  have hl : ((q : R[X])-X).natDegree ≤ 1 :=
    natDegree_sub_le _ _ |>.trans (by simp)
  have hr : ((↑(s+N) : R[X])-((q : R[X])-X)).natDegree ≤ 1 :=
    natDegree_sub_le _ _ |>.trans (max_le (by rw [natDegree_natCast]; decide) hl)
  refine natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hl))
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ hr))).trans ?_)
  simp only [descPochhammer_natDegree, mul_one]
  omega

/-- F a is the a-th layer already restricted to the line of indices.
U represents T+u. Terms with a ≥ N can be dropped modulo U^N. -/
noncomputable def indexSum (s q j : ℕ) (U : R) (F : ℕ → R[X]) : R :=
  ∑ a ∈ range (q-j+1), U^a * (s.choose (q-j-a) : R) * (F a).eval (j : R)

noncomputable def indexPoly (s q N : ℕ) (U : R) (F : ℕ → R[X]) : R[X] :=
  ∑ a ∈ range N, C (U^a) * ratioPoly R s q N a * F a

theorem index_degree (U : R) (F : ℕ → R[X]) (hF : ∀ a < N, (F a).natDegree ≤ b) :
    (indexPoly s q N U F).natDegree ≤ N+b := by
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have h := mem_range.mp ha
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (hF a h))
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact ratio_degree h.le)

omit [IsDomain R] in
theorem index_congruence (hs : q ≤ s) (hj : j ≤ q) (U : R) (F : ℕ → R[X]) :
    U^N ∣ (↑((s+N).descFactorial N) : R) * indexSum s q j U F -
      (↑((s+N).choose (q-j)) : R) * (indexPoly s q N U F).eval (j : R) := by
  classical
  let L := range (q-j+1)
  let I := range N
  let f := fun a : ℕ => U^a * (s.choose (q-j-a) : R) * (F a).eval (j : R)
  have he : (↑((s+N).choose (q-j)) : R) * (indexPoly s q N U F).eval (j : R) =
      ↑((s+N).descFactorial N) * ∑ a ∈ L ∩ I, f a := by
    rw [indexPoly,eval_finsetSum,mul_sum,mul_sum]
    change ∑ a ∈ I, _ = _
    rw [← sum_filter_of_ne (s := I) (p := fun a => a ∈ L) (by
      intro a hai h
      by_contra h'
      have hh := ratio_eval (R := R) hs hj (mem_range.mp hai).le
      rw [ite_eq_right (show ¬ a ≤ q-j by simpa [L] using h')] at hh
      simp only [eval_mul,eval_C] at h
      apply h
      linear_combination U^a * (F a).eval (j : R) * hh)]
    rw [filter_mem_eq_inter, inter_comm]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ha,ha'⟩ := mem_inter.mp ha
    have hh := ratio_eval (R := R) hs hj (mem_range.mp ha').le
    rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp ha))] at hh
    simp only [eval_mul,eval_C,f]
    linear_combination U^a * (F a).eval (j : R) * hh
  rw [he,← mul_sub]
  apply dvd_mul_of_dvd_right
  change U^N ∣ (∑ a ∈ L, f a) - ∑ a ∈ L ∩ I, f a
  rw [← sum_sdiff_eq_sub (inter_subset_left (s₁ := L) (s₂ := I))]
  apply dvd_sum
  intro a ha
  have h : N ≤ a := by
    obtain ⟨ha,h⟩ := mem_sdiff.mp ha
    exact Nat.le_of_not_gt (fun h' => h (mem_inter.mpr ⟨ha,mem_range.mpr h'⟩))
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _) _

section Prime
variable [Fact p.Prime]

theorem unit_factor {l k : ℕ} (hl : l < p) (hk : k ∣ l.factorial) :
    IsUnit (k : (ZMod p)[X]) := by
  have h : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hl.not_ge ((Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp (h.trans hk))
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr h).map (C : ZMod p →+* (ZMod p)[X])

theorem unit_choose {k l : ℕ} (hl : l < p) (hk : k ≤ l) :
    IsUnit (l.choose k : (ZMod p)[X]) := by
  apply unit_factor hl
  exact ⟨k.factorial * (l-k).factorial, by rw [← mul_assoc,
    Nat.choose_mul_factorial_mul_factorial hk]⟩

/-- Sections 5 and 7: propagate the short initial interval of divisibilities
to the entire top layer, including the case q < N+b. -/
theorem propagate_index (hs : q ≤ s) (hp : s+N < p)
    (U : (ZMod p)[X]) (F : ℕ → (ZMod p)[X][X])
    (hF : ∀ a < N, (F a).natDegree ≤ b)
    (hi : ∀ j ≤ min q (N+b), U^N ∣ indexSum s q j U F) :
    ∀ j ≤ q, U^N ∣ indexSum s q j U F := by
  intro j hj
  by_cases hshort : q ≤ N+b
  · exact hi j (le_min hj (hj.trans hshort))
  have init (i : ℕ) (hi' : i ≤ N+b) :
      U^N ∣ (indexPoly s q N U F).eval (i : (ZMod p)[X]) := by
    have hq : i ≤ q := by omega
    apply (unit_choose hp (show q-i ≤ s+N by omega)).dvd_mul_left.mp
    have hd := dvd_mul_of_dvd_right (hi i (le_min hq hi')) (↑((s+N).descFactorial N) : (ZMod p)[X])
    simpa only [sub_sub_cancel] using dvd_sub hd (index_congruence (N := N) hs hq U F)
  have ht := propagate _ _ (index_degree (s := s) (q := q) U F hF) init j
  apply (unit_factor hp (show (s+N).descFactorial N ∣ (s+N).factorial from
    ⟨(s+N-N).factorial, by rw [mul_comm,Nat.factorial_mul_descFactorial (by omega)]⟩)).dvd_mul_left.mp
  simpa only [sub_add_cancel] using dvd_add (index_congruence (N := N) hs hj U F)
    (dvd_mul_of_dvd_right ht (↑((s+N).choose (q-j)) : (ZMod p)[X]))
end Prime
end Paley

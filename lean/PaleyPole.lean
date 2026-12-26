import PaleyEncoding

/-! A coefficient model for the pole argument. The leading exponent pair
is ordered lexicographically, first by the pole in T+u. -/
namespace Paley.Norm
open Polynomial Finset
variable {p s q i j e J : ℕ} [Fact p.Prime]

def Supported (q : ℕ) (A : Arr p) : Prop := ∀ i j, q ≤ i+j → A i j = 0

noncomputable def rise (s : ℕ) (f : ℕ → (ZMod p)[X]) : ℕ → (ZMod p)[X]
  | 0 => 0
  | n+1 => ((s : (ZMod p)[X])-n)*f n

noncomputable def step (s : ℕ) (A : Arr p) : Arr p := fun i j =>
  derivative (A i j) + rise s (fun r => A r j) i + rise s (A i) j

/-- Multiplication by (T+v)^k when the second pole is at least k. -/
def lower (A : Arr p) (k : ℕ) : Arr p := fun i j => A i (j+k)

omit [Fact p.Prime] in
theorem Supported.lowered {A : Arr p} (h : Supported q A) (k : ℕ) :
    Supported q (lower A k) :=
  fun i j hij => h i (j+k) (by omega)

theorem Supported.next {A : Arr p} (h : Supported q A) (s : ℕ) :
    Supported (q+1) (step s A) := by
  intro i j hij
  unfold step
  rw [h i j (by omega),map_zero,zero_add]
  have hx : rise s (fun r => A r j) i = 0 := by
    cases i with
    | zero => rfl
    | succ i => rw [rise,h i j (by omega),mul_zero]
  rw [hx,zero_add]
  cases j with
  | zero => rfl
  | succ j => rw [rise,h i j (by omega),mul_zero]

theorem Supported.iter {A : Arr p} (h : Supported q A) (s n : ℕ) :
    Supported (q+n) ((step s)^[n] A) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.next s

structure Leading (A : Arr p) (i j : ℕ) : Prop where
  nz : A i j ≠ 0
  above : ∀ m n, i < m ∨ (i=m ∧ j < n) → A m n = 0

omit [Fact p.Prime] in
theorem leading_exists {A : Arr p} (h : Supported q A) (hn : A ≠ 0) :
    ∃ i j, i+j < q ∧ Leading A i j := by
  classical
  let S := (range q ×ˢ range q).filter (fun z => A z.1 z.2 ≠ 0)
  have mem (i j : ℕ) (hij : A i j ≠ 0) : (i,j) ∈ S := by
    have ht := lt_of_not_ge (hij ∘ h i j)
    simp [S,show i < q by omega,show j < q by omega,hij]
  have hs : S.Nonempty := by
    by_contra he
    exact hn (funext fun i => funext fun j => by
      by_contra hh; exact he ⟨(i,j),mem i j hh⟩)
  obtain ⟨⟨i,k⟩,hik,hmax⟩ := exists_max_image S Prod.fst hs
  obtain ⟨j,hj,hm⟩ := exists_max_image ((range q).filter (fun j => A i j ≠ 0)) id
    (show ((range q).filter (fun j => A i j ≠ 0)).Nonempty from
      ⟨k,mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hik).1).2,(mem_filter.mp hik).2⟩⟩)
  have hne := (mem_filter.mp hj).2
  refine ⟨i,j,lt_of_not_ge (hne ∘ h i j),hne,?_⟩
  intro m n haut
  by_contra hmn
  rcases haut with hh | ⟨rfl,hh⟩
  · exact hh.not_ge (hmax _ (mem m n hmn))
  · exact hh.not_ge (hm n (mem_filter.mpr
      ⟨(mem_product.mp (mem_filter.mp (mem _ _ hmn)).1).2,hmn⟩))

omit [Fact p.Prime] in
theorem Leading.lowered {A : Arr p} (h : Leading A i j) {k : ℕ} (hk : k ≤ j) :
    Leading (lower A k) i (j-k) := by
  constructor
  · simpa only [lower,Nat.sub_add_cancel hk] using h.nz
  · exact fun m n hmn => h.above m (n+k) (by omega)

theorem Leading.next {A : Arr p} (h : Leading A i j) (his : i < s) (hs : s < p) :
    Leading (step s A) (i+1) j := by
  have he (m n : ℕ) (hm : i < m) : step s A m n = rise s (fun r => A r n) m := by
    unfold step
    rw [h.above m n (.inl hm),map_zero,zero_add]
    cases n with
    | zero => simp [rise]
    | succ n => rw [rise,h.above m n (.inl hm),mul_zero,add_zero]
  constructor
  · rw [he _ _ (by omega),rise]
    apply mul_ne_zero _ h.nz
    have hne : ((s-i : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [← Nat.cast_sub his.le,← map_natCast (C : ZMod p →+* (ZMod p)[X])]
    exact C_ne_zero.mpr hne
  · intro m n hm
    rw [he m n (by omega)]
    cases m with
    | zero => rfl
    | succ m => rw [rise,h.above m n (by omega),mul_zero]

theorem Leading.iter {A : Arr p} (h : Leading A i j) (n : ℕ)
    (his : i+n ≤ s) (hs : s < p) : Leading ((step s)^[n] A) (i+n) j := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (by omega)).next (by omega) hs

/-- Distinct poles in the first coordinate separate derivative orders.
Within an order the shifts have distinct second leading exponents. -/
theorem pole_independent {A : Arr p} (h : Leading A i j)
    (hj : e ≤ j+1) (hi : i+J ≤ s) (hs : s < p) :
    LinearIndependent (ZMod p)[X]
      (fun z : Orders J e => (step s)^[z.1.val] (lower A z.2.val)) := by
  classical
  let F := fun z : Orders J e => (step s)^[z.1.val] (lower A z.2.val)
  have hlead (z : Orders J e) : Leading (F z) (i+z.1.val) (j-z.2.val) :=
    (h.lowered (by omega)).iter _ (by omega) hs
  apply Fintype.linearIndependent_iff.mpr
  intro c hc z
  by_contra hn
  let S := univ.filter (fun w => c w ≠ 0)
  obtain ⟨a,ha,hmax⟩ := S.exists_max_image (fun w => w.1.val)
    ⟨z,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  obtain ⟨b,hb,hmin⟩ := (S.filter fun w => w.1.val = a.1.val).exists_min_image
    (fun w => w.2.val) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  have hb' := mem_filter.mp hb
  let m := i+b.1.val
  let n := j-b.2.val
  have hh := congrArg (fun D : Arr p => D m n) hc
  change (∑ w, c w • F w) m n = 0 at hh
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  rw [sum_eq_single_of_mem b (mem_univ _)] at hh
  · exact mul_ne_zero (mem_filter.mp hb'.1).2 (hlead b).nz hh
  · intro w _ hw
    by_cases hz : c w = 0
    · rw [hz,zero_mul]
    have hw' : w ∈ S := mem_filter.mpr ⟨mem_univ _,hz⟩
    have h1 := hmax w hw'
    apply mul_eq_zero_of_right
    apply (hlead w).above
    unfold m n
    by_cases h2 : w.1.val = a.1.val
    · have h3 := hmin w (mem_filter.mpr ⟨hw',h2⟩)
      have h4 : w.2.val ≠ b.2.val := fun he => hw (Prod.ext
        (Fin.ext (h2.trans hb'.2.symm)) (Fin.ext he))
      omega
    · omega
end Paley.Norm

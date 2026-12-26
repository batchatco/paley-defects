import PaleyRaiseMove

/-! Lexicographic pivots and translations inside the enlarged kernel. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

variable {B : Finset (ZMod p)} {f : Arr p (m+1)} {a : V (m+1)}

def lead (f : Arr p d) (a : V d) := f a ≠ 0 ∧ ∀ x, f x ≠ 0 → toLex x ≤ toLex a

theorem lead.move_by (hl : lead f a) (b : V (m+1)) :
    lead (move b f) (a+b) := by
  refine ⟨by rw [move_add]; exact hl.1,?_⟩
  intro x hx
  unfold move at hx
  split at hx
  · rename_i hb
    have h := add_le_add_left (hl.2 _ hx) (toLex b)
    rwa [← toLex_add,← toLex_add,show x-b+b = x by funext i; exact Nat.sub_add_cancel (hb i)] at h
  exact (hx rfl).elim

theorem lex_bump (a : V (m+1)) : toLex a < toLex (a+unitV 0) :=
  ⟨0,fun i hi => (Fin.not_lt_zero i hi).elim,by simp [unitV]⟩

theorem up_support (hl : lead f a) (i : Fin (m+1)) (x : V (m+1))
    (hx : up s i f x ≠ 0) : toLex x ≤ toLex (a+unitV i) := by
  unfold up move at hx
  split at hx
  · rename_i hi
    have hh := (mul_ne_zero_iff.mp hx).2
    have h := add_le_add_left (hl.2 _ hh) (toLex (unitV i))
    rwa [← toLex_add,← toLex_add,show x-unitV i+unitV i = x by
      funext j; exact Nat.sub_add_cancel (hi j)] at h
  exact (hx rfl).elim

theorem other_lower (a : V (m+1)) (i : Fin (m+1)) (hi : i ≠ 0) :
    toLex (a+unitV i) < toLex (a+unitV 0) :=
  ⟨0,fun j hj => (Fin.not_lt_zero j hj).elim,by simp [unitV,Ne.symm hi]⟩

theorem lead.raised (hl : lead f a) (hs : a 0 < s) (hp : s < p) :
    lead (op s f) (a+unitV 0) := by
  have hz (x : V (m+1)) (hx : toLex a < toLex x) : f x = 0 :=
    by_contra fun hn => hx.not_ge (hl.2 x hn)
  constructor
  · rw [op,hz _ (lex_bump a),map_zero,zero_add,sum_eq_single_of_mem 0 (mem_univ _)]
    · rw [up,move_add]
      apply mul_ne_zero _ hl.1
      rw [← Nat.cast_sub hs.le]
      have h : ((s-a 0 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne,ZMod.natCast_eq_zero_iff]
        exact fun he => (Nat.le_of_dvd (by omega) he).not_gt (by omega)
      rw [← map_natCast (C : ZMod p →+* (ZMod p)[X])]
      exact C_ne_zero.mpr h
    · intro i _ hi
      exact by_contra fun h => (other_lower a i hi).not_ge (up_support hl i _ h)
  · intro x hx
    by_contra! h
    apply hx
    rw [op,hz x ((lex_bump a).trans h),map_zero,zero_add]
    apply sum_eq_zero
    intro i _
    by_contra hn
    have hh := up_support hl i x hn
    by_cases hi : i = 0
    · subst i; exact h.not_ge hh
    exact h.not_ge (hh.trans (other_lower a i hi).le)

def pivots (B : Finset (ZMod p)) (s E R d : ℕ) : Finset (V d) := by
  classical
  exact (cube d R).filter fun a => ∃ f, solution B s E R f ∧ lead f a

theorem pivot_iff {x : V d} : x ∈ pivots B s E R d ↔ ∃ g, solution B s E R g ∧ lead g x := by
  classical
  rw [pivots,mem_filter]
  exact and_iff_right_of_imp fun ⟨_,hf,hl⟩ => (space_short hf.1).inside _ hl.1


def along (m n : ℕ) : V (m+1) := Fin.cons n (fun _ => 0)

theorem raised_many (ha : a ∈ pivots B s E R (m+1)) {n : ℕ}
    (hs : R+n ≤ s) (hp : s < p) :
    a+along m n ∈ pivots B s E (R+n) (m+1) := by
  induction n with
  | zero =>
    have hz : along m 0 = 0 := by funext i; cases i using Fin.cases <;> simp [along]
    rwa [hz,add_zero]
  | succ n ih =>
    obtain ⟨g,hg,hL⟩ := pivot_iff.mp (ih (by omega))
    have hs' := cube_iff.mp ((space_short hg.1).inside _ hL.1) 0
    have he : along m (n+1) = along m n + unitV 0 := by
      funext i; cases i using Fin.cases <;> simp [along,unitV]
    rw [he,← add_assoc,pivot_iff]
    have he2 := hL.raised (hs'.trans_le (show R+n ≤ s by omega)) hp
    rw [← add_assoc a]
    exact ⟨op s g,hg.op_step,he2⟩

theorem expand_pivots {r : ℕ} (hs : R+r+m*h ≤ s) (hp : s+h < p) :
    Paley.Box.expand (pivots B s E R (m+1)) (Paley.Box.sides m r h) ⊆
      pivots B (s+h) (E+h) (R+r+m*h) (m+1) := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Paley.Box.mem_expand.mp hx
  let n := x 0 - y 0
  let b : V (m+1) := Fin.cons 0 (fun i => x i.succ - y i.succ)
  have hn : n ≤ r := by
    have hh := (hxy 0).2
    simp only [Paley.Box.sides,Fin.cons_zero] at hh
    unfold n; omega
  have hb (i) : b i ≤ h := by
    cases i using Fin.cases
    · simp [b]
    · rename_i j
      have hh := (hxy j.succ).2
      simp only [Paley.Box.sides,Fin.cons_succ] at hh
      simp only [b,Fin.cons_succ]; omega
  have hw : wt b ≤ m*h := by
    rw [wt,Fin.sum_univ_succ,show b 0 = 0 by simp [b],zero_add]
    exact (sum_le_card_nsmul _ _ h fun i _ => hb i.succ).trans (by simp)
  have he : y+along m n+b = x := by
    funext i
    have hh := (hxy i).1
    cases i using Fin.cases <;> simp [along,b,n, Nat.add_sub_of_le hh]
  obtain ⟨g,hg,hl⟩ := pivot_iff.mp (raised_many hy (n := n) (by omega) (by omega))
  rw [← he,pivot_iff]
  exact ⟨_,hg.shift hp hb (by omega) hs,hl.move_by b⟩

end
end Paley.Raise

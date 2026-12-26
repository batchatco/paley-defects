import PaleyAgreementRank

/-! Produce many distinct leading positions from a single grid agreement. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

variable {B : Finset (ZMod p)} {L r M : ℕ} {a : V (m+1)} {f : Arr p (m+1)}

theorem agree.many (hf : agree B s E R L f) (ha : lead f a)
    (hc : (s : (ZMod p)[X]) + ↑L = ↑R)
    (hr : R+r ≤ s) (hp : s < p) :
    ∃ g, agree B s E (R+r) (L+r) g ∧ lead g (a+along m r) := by
  induction r with
  | zero =>
    have hz : along m 0 = 0 := by funext i; cases i using Fin.cases <;> simp [along]
    rw [hz,add_zero]; exact ⟨_,hf,ha⟩
  | succ n ih =>
    obtain ⟨g,hg,hl⟩ := ih (by omega)
    have hi := cube_iff.mp ((space_short hg.1).inside _ hl.1) 0
    have he : along m (n+1) = along m n + unitV 0 := by
      funext i; cases i using Fin.cases <;> simp [along,unitV]
    rw [he,← add_assoc a]
    refine ⟨_,hg.raised ?_,hl.raised (hi.trans_le (by omega)) hp⟩
    rw [Nat.cast_add,Nat.cast_add,← add_assoc,hc]

abbrev offsets (m r h : ℕ) := Fin (r+h+1) × Tail m (h+1)

def offset (z : offsets m r h) := glue z.1.val z.2

theorem offset_inj : Function.Injective (offset (m := m) (r := r) (h := h)) := by
  intro x y he
  apply Prod.ext
  · have := congrFun he 0
    exact Fin.ext (by simpa [offset,glue] using this)
  · apply coords_inj
    funext i
    simpa [offset,glue] using congrFun he i.succ

theorem agree.offset_lead (hf : agree B s E R L f) (ha : lead f a)
    (hc : (s : (ZMod p)[X]) + ↑L = ↑R) (hp : s+h < p)
    (hw : R+r+(m+1)*h ≤ M) (hm : M ≤ s) (z : offsets m r h) :
    ∃ g, agree B (s+h) (E+h) M (L+(M-(R+h))) g ∧ lead g (a+offset z) := by
  let n := min z.1.val r
  let b : V (m+1) := glue (z.1.val-n) z.2
  have hn : n ≤ r := min_le_right _ _
  have h0 : n ≤ z.1.val := min_le_left _ _
  have hb (i) : b i ≤ h := by
    cases i using Fin.cases
    · simp only [b,glue,Fin.cons_zero,n]
      have := z.1.isLt
      omega
    · rename_i i
      simp only [b,glue,Fin.cons_succ,coords]
      exact Nat.le_of_lt_succ (z.2 i).isLt
  have hw' : wt b ≤ (m+1)*h :=
    (sum_le_card_nsmul _ _ h fun i _ => hb i).trans (by simp)
  have he : along m n+b = offset z := by
    funext i
    cases i using Fin.cases <;> simp [along,b,glue,offset,Nat.add_sub_of_le h0]
  have hh : h ≤ (m+1)*h := by rw [Nat.succ_mul]; omega
  obtain ⟨g,hg,hl⟩ := hf.many ha hc (r := n) (by omega) (by omega)
  rw [← he,← add_assoc a,show L+(M-(R+h)) = L+n+(M-(R+n+h)) by omega]
  exact ⟨_,hg.shift hp hb (by omega) hm _ (by omega),hl.move_by b⟩

theorem lead_exists {f : Arr p d} (hf : short R f) (hn : f ≠ 0) :
    ∃ a, lead f a := by
  obtain ⟨a,ha⟩ : ∃ a, f a ≠ 0 := Function.ne_iff.mp hn
  let S := (cube d R).filter fun i => f i ≠ 0
  have hi (i) (h : f i ≠ 0) : i ∈ S := mem_filter.mpr ⟨hf.inside _ h,h⟩
  obtain ⟨x,hx,hm⟩ := exists_max_image S toLex ⟨a,hi a ha⟩
  exact ⟨x,(mem_filter.mp hx).2,fun i he => hm _ (hi i he)⟩

theorem agreement_lift (hf : agree B s E R L f) (hn : f ≠ 0)
    (hc : (s : (ZMod p)[X]) + ↑L = ↑R) (hp : s+h < p)
    (hw : R+r+(m+1)*h ≤ M) (hm : M ≤ s) :
    (r+h+1)*(h+1)^m ≤ muDim B (s+h) (E+h) (m+1) M + (E+h)^(m+1) := by
  obtain ⟨a,ha⟩ := lead_exists (space_short hf.1) hn
  let F : offsets m r h → V (m+1) := fun z => a+offset z
  have hi : Function.Injective F := fun _ _ he => offset_inj (add_left_cancel he)
  have hd : (univ.image F).card = (r+h+1)*(h+1)^m := by
    rw [card_image_of_injective _ hi,card_univ]
    simp only [offsets,Fintype.card_prod,Tail,Growing.Box,Fintype.card_fun,Fintype.card_fin]
  rw [← hd]
  apply agreement_rank (L := L+(M-(R+h)))
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  exact hf.offset_lead ha hc hp hw hm z

end
end Paley.Raise

import PaleyEvaluation

/-! Reduction of Section 4 to a family of independent pole derivatives.
The normalized rank and scalar-system arguments are internal to Lean. -/
namespace Paley.Norm
open Polynomial Matrix Finset
variable {p s R b P e J t : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}

abbrev Small (e : ℕ) := Fin (2*e) × Fin (2*e)
abbrev Orders (J e : ℕ) := Fin J × Fin e

/-- Je independent arrays in the normalized space, whose evaluations
belong to the span of 4e² common functions on the grid. -/
def Family (B : Finset (ZMod p)) (s R b J e : ℕ) : Prop :=
  ∃ (F : Orders J e → Arr p)
    (D : Matrix (B × B) (Small e) (ZMod p)[X])
    (g : Orders J e → Small e → (ZMod p)[X]),
    LinearIndependent (ZMod p)[X] F ∧
    (∀ z, F z ∈ space p s R b) ∧
    ∀ z (y : B × B), value R (F z) y.1 y.2 = (D *ᵥ g z) y

theorem family_system (P : ℕ) (h : Family B s R b J e) :
    ∃ a ν, a ≤ R*(b+1) ∧ ν ≤ a ∧ J*e ≤ ν+4*e^2 ∧
      ∃ (L : Scalars p a (P+1) →ₗ[ZMod p] Scalars p (a-ν) (P+1+2*R))
        (D : Coeffs p (LinearMap.ker L)),
        ∀ x, x ≠ 0 → ∃ q g, q < R ∧ GridVector D x B s q b P g := by
  obtain ⟨F,D,g,hi,hm,he⟩ := h
  obtain ⟨a,ha,tag,hli,hspace⟩ := select_basis p s R b
  have hx (z : Orders J e) : ∃ x, combine s tag x = F z := by
    have h := hm z
    rw [hspace,Submodule.mem_span_range_iff_exists_fun] at h
    simpa only [combine,Fintype.linearCombination_apply] using h
  choose f hf using hx
  have hif : LinearIndependent (ZMod p)[X] f := by
    apply LinearIndependent.of_comp (combine s tag)
    rwa [show combine s tag ∘ f = F from funext hf]
  have hgrid (z) : table B s tag *ᵥ f z = D *ᵥ g z := by
    funext y
    rw [table_value,hf,he]
  obtain ⟨ν,hν,hv,L,hl⟩ := Rows.scalar_system (table B s tag) P (2*R)
    (table_degree B tag) D f g hif hgrid
  simp only [Small,Orders,Fintype.card_prod,Fintype.card_fin] at hv hν
  have hcard : Fintype.card (Fin a) = a := Fintype.card_fin _
  let E : (Fin a → (ZMod p)[X]) →ₗ[ZMod p] Arr p :=
    (combine s tag).restrictScalars (ZMod p)
  let inp := Rows.unpack p P (Fin a)
  let C' : Coeffs p (LinearMap.ker L) := fun i j =>
    ((LinearMap.proj j : (ℕ → (ZMod p)[X]) →ₗ[ZMod p] (ZMod p)[X]).comp
      (LinearMap.proj i : Arr p →ₗ[ZMod p] (ℕ → (ZMod p)[X]))).comp
        (E.comp (inp.comp (LinearMap.ker L).subtype))
  refine ⟨Fintype.card (Fin a),ν,by omega,by omega,by linarith only [hv],L,C',?_⟩
  intro x hx
  obtain ⟨hn,hg⟩ := hl x hx
  exact make_grid hli C' x _ (Rows.unpack_degree x.val) hn (fun _ _ => rfl) hg

def PoleStep (B : Finset (ZMod p)) (t e J : ℕ) : Prop :=
  Agreement B t e J → Family B (p-t+2*e-1) (2*J+4*e) (4*e-2) J e

theorem encoding_of_poles (he : 0 < e) (pole : PoleStep B t e J) :
    Encoding B t e J := by
  intro h
  obtain ⟨a,ν,ha,hν,hv,hl⟩ := family_system (47*J) (pole h)
  refine ⟨a,ν,ha.trans ?_,hν,hv,hl⟩
  rw [mul_comm (4*e)]
  exact Nat.mul_le_mul_left _ (by omega)

/-- This implication also works with the wider 500eJ ≤ n² window. -/
theorem separation (w : Wide p t B.card e J) (pole : PoleStep B t e J) :
    ¬ Agreement B t e J := by
  intro h
  obtain ⟨a,ν,ha,hν,hv,L,D,hg⟩ := family_system (159*J/4) (pole h)
  have he := w.pos
  have hdim : a ≤ 4*e*(2*J+4*e) := ha.trans (by
    rw [mul_comm (4*e)]
    exact Nat.mul_le_mul_left _ (by omega))
  exact hv.not_gt (normalized_descent w rfl rfl hdim hν L D hg)

theorem wide_bound {A : Finset (ZMod p)} {H : Subgroup (ZMod p)ˣ}
    {c : ZMod p → (ZMod p)ˣ} (w : Wide p (Nat.card H) B.card e J)
    (pole : PoleStep B (Nat.card H) e J) :
    A.card*e*J ≤ 2*J*defect A B H c + 2*Nat.card H*e + 4*e*J + 4*J^2 := by
  have he := w.small
  have hj := w.size.trans_le w.nj
  have h : ∀ a : A, Nonempty (Nodes B (exceptions B H c a) e) := by
    intro a
    classical
    exact nodes_exist (filter_subset _ _) (by omega)
  let nodes := fun a => Classical.choice (h a)
  have hp : J ≤ p := by have := w.jt; have := w.proper; omega
  obtain ⟨test,ht⟩ := construction_of_compression w.pos hj
    (compression w.pos hj hp) nodes
  apply explicit_of_slice _ _ _ _ w.pos
  apply slice_dimension nodes test
  intro x hx v hv
  by_contra hn
  exact separation w pole (ht x hx ⟨v,hv,hn⟩)
end Paley.Norm

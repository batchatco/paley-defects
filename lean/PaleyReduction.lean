import PaleyGrid
import PaleySlices

/-! Intermediate reductions for Theorem 1. The two construction statements
are proved in PaleyCompression and PaleyTheoremOne. -/
namespace Paley
open Polynomial Finset
variable {p e J t : ℕ} [Fact p.Prime]

theorem proper_size (H : Subgroup (ZMod p)ˣ) (hh : H ≠ ⊤) : 2*Nat.card H < p := by
  have he : Nat.card (ZMod p)ˣ = p-1 := by rw [Nat.card_units, Nat.card_zmod]
  obtain ⟨k,hk⟩ := H.card_subgroup_dvd_card
  have hle := H.card_le_card_group
  have hne : Nat.card H ≠ Nat.card (ZMod p)ˣ := fun h => hh (H.eq_top_of_card_eq h)
  have hk' : 2 ≤ k := by
    by_contra! h
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp only [mul_zero,mul_one] at hk <;> omega
  have := Nat.mul_le_mul_left (Nat.card H) hk'
  omega

/-- A polynomial in the two grid labels of separate degrees below e. -/
abbrev Box (p e : ℕ) := Fin e → Fin e → (ZMod p)[X]

noncomputable def boxValue (Q : Box p e) (v : Fin 2 → ZMod p) :=
  ∑ i, ∑ j, Q i j * C (v 0 ^ i.val * v 1 ^ j.val)

/-- Coefficient W_j multiplied through by BOTH factors of the common
denominator. Individual exponents are nonnegative because j < J. -/
noncomputable def weight (t J : ℕ) (j : Fin J) (v : Fin 2 → ZMod p) : (ZMod p)[X] :=
  ∑ i ∈ range (j.val+1),
    (↑((t+i-1).choose i * (t+(j.val-i)-1).choose (j.val-i)) : (ZMod p)[X]) *
      (X+C (v 0))^(J-i) * (X+C (v 1))^(J-(j.val-i))

def Agreement (B : Finset (ZMod p)) (t e J : ℕ) : Prop :=
  ∃ (Q : Box p e) (W : Fin J → Box p e),
    (∃ v, (∀ i, v i ∈ B) ∧ boxValue Q v ≠ 0) ∧
    ∀ v, (∀ i, v i ∈ B) →
      boxValue Q v * ((X+C (v 0))*(X+C (v 1)))^(t+J) =
        ∑ j, boxValue (W j) v * weight t J j v

/-- Section 3 construction. Build the high-coefficient tests
from the reduced W-list and prove the cleared identity on the grid. -/
def Construction (A B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (e J : ℕ) : Prop :=
  ∀ s : ∀ a : A, Nodes B (exceptions B H c a) e,
    ∃ test : Data A 2 J s →ₗ[ZMod p] (Fin (sliceCost (Nat.card H) 2 e J) → ZMod p),
      ∀ x, test x = 0 → (∃ v, (∀ i, v i ∈ B) ∧ slicePoly s v x ≠ 0) →
        Agreement B (Nat.card H) e J

/-- Section 4 and start of Section 5. From an agreement, obtain
Je − 4e² independent relations and encode the cleared independent rows
using the normalized coefficient formula. -/
def Encoding (B : Finset (ZMod p)) (t e J : ℕ) : Prop :=
  let R := 2*J+4*e
  let P := 47*J
  Agreement B t e J →
    ∃ a ν, a ≤ 4*e*R ∧ ν ≤ a ∧ J*e ≤ ν+4*e^2 ∧
      ∃ (L : Scalars p a (P+1) →ₗ[ZMod p] Scalars p (a-ν) (P+1+2*R))
        (D : Coeffs p (LinearMap.ker L)),
        ∀ x, x ≠ 0 → ∃ q g, q < R ∧ GridVector D x B (p-t+2*e-1) q (4*e-2) P g

theorem separation_of_encoding {B : Finset (ZMod p)} (w : Window p t B.card e J)
    (encode : Encoding B t e J) : ¬ Agreement B t e J := by
  intro agree
  obtain ⟨a,ν,ha,hν,hv,L,D,h⟩ := encode agree
  apply no_large_relation_space D w w.cutoffs ha hv (kernel_budget hν L)
  intro x hx
  obtain ⟨q,g,hq,hg⟩ := h x hx
  have ht := w.proper
  have hj := w.jt
  have hn := w.nj
  have he := w.small
  have hN := w.cutoffs.short
  exact ⟨_,q,_,hq,hg.presented (by omega) (by omega)⟩

variable {A B : Finset (ZMod p)} {H : Subgroup (ZMod p)ˣ} {c : ZMod p → (ZMod p)ˣ}

theorem slice_of_bridges (w : Window p (Nat.card H) B.card e J)
    (build : Construction A B H c e J) (enc : Encoding B (Nat.card H) e J) :
    sliceCount A (rowCount B H c) 2 e J ≤ sliceCost (Nat.card H) 2 e J := by
  have hs := w.small
  have h : ∀ a : A, Nonempty (Nodes B (exceptions B H c a) e) := by
    intro a
    apply nodes_exist _ (by omega)
    classical
    exact filter_subset _ _
  let s := fun a => Classical.choice (h a)
  obtain ⟨test,ht⟩ := build s
  apply slice_dimension s test
  intro x hx v hv
  by_contra hn
  exact separation_of_encoding w enc (ht x hx ⟨v,hv,hn⟩)

/-- Theorem 1 (1), conditional on the two constructions. -/
theorem explicit_reduction (w : Window p (Nat.card H) B.card e J)
    (build : Construction A B H c e J) (enc : Encoding B (Nat.card H) e J) :
    A.card*e*J ≤ 2*J*defect A B H c + 2*Nat.card H*e + 4*e*J + 4*J^2 :=
  explicit_of_slice A B H c w.pos (slice_of_bridges w build enc)

/-- Theorem 1, second assertion with the same explicit dependencies. -/
theorem quantitative_reduction (hh : H ≠ ⊤)
    (hm : 500 ≤ A.card) (ht : A.card*B.card ≤ Nat.card H)
    (hs : 6000*Nat.card H ≤ A.card*B.card^2)
    (hc : 2000000*(Nat.card H)^2 ≤ A.card^3*B.card^2)
    (build : ∀ e J, Window p (Nat.card H) B.card e J → Construction A B H c e J)
    (enc : ∀ e J, Window p (Nat.card H) B.card e J → Encoding B (Nat.card H) e J) :
    (A.card*B.card)^2 ≤ 30000*Nat.card H*defect A B H c := by
  apply quantitative_of_gap Nat.card_pos (proper_size H hh) hm ht hs hc
  intro e J w
  exact gap_of_slice A _ w.pos (slice_of_bridges w (build e J w) (enc e J w))
end Paley

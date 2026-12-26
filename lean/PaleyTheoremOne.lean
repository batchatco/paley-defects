import PaleyImages

/-! Theorem 1, including the improved normalized window. -/
namespace Paley
open Polynomial Finset Matrix
namespace Norm
variable {p t e J R s h : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}

theorem family_of_start (w : Wide p t B.card e J)
    (hh : h = 2*e-1) (hs : s = p-t+h) (hr : R = 2*J+4*e)
    (Q : Box p e) (Z : Fin J → Box p e) (hne : start t h Z ≠ 0)
    (himage : ∀ k, k+e ≤ h+1 → ∀ v : Fin 2 → ZMod p, (∀ i, v i ∈ B) →
      gridL R (v 0) (v 1) (lower (start t h Z) k) =
        common t h R (v 0) (v 1) * (X+C (v 1))^k * boxValue Q v) : Family B s R (2*h) J e := by
  classical
  have he := w.pos
  have hn := w.size
  have hj := w.nj
  have ht := w.jt
  have hp := w.proper
  have hb := w.small
  let A := start t h Z
  let F := fun z : Orders J e => (step s)^[z.1.val] (lower A z.2.val)
  have hmem (k : ℕ) (hk : k < e) : lower A k ∈ space p s (J+2*h) (2*h) := by
    rw [hs]
    exact start_space Z (by omega) (by omega) (by omega) (by omega) (by omega)
  have hf (z : Orders J e) : F z ∈ space p s R (2*h) :=
    enlarge (iterate_mem (hmem _ z.2.isLt) z.1.val) (by omega)
  have hA : Supported (J+2*h) A := space_support (hmem 0 he)
  obtain ⟨i,j,hij,hlead⟩ := leading_exists hA hne
  have hlow : e ≤ j+1 := by
    by_contra! h
    exact hlead.nz (start_low Z i j (by omega))
  have hi : LinearIndependent (ZMod p)[X] F :=
    pole_independent hlead hlow (by omega) (by omega)
  let D : Matrix (Grid B) (Small e) (ZMod p)[X] :=
    Matrix.of fun y l => common t h R y.1 y.2 * mono B l y
  have hrep (z : Orders J e) :
      ∃ g : Small e → (ZMod p)[X], ∀ y : Grid B,
        value R (F z) y.1 y.2 = (D *ᵥ g) y := by
    obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)[X]).mp
      (images_derivative (images_box B Q z.2.isLt) z.1.val)
    refine ⟨g,?_⟩
    intro y
    have hgre := congrFun hg y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hgre
    have h0 : gridL R y.1.val y.2.val (lower A z.2.val) =
        common t h R y.1.val y.2.val * ((X+C y.2.val)^z.2.val * boxValue Q (pair y)) := by
      rw [← mul_assoc]
      exact himage _ (by omega) (pair y) (pair_mem y)
    have h1 := iter_image (n := z.1.val) (space_support (hmem _ z.2.isLt))
      (by omega : J+2*h+z.1.val ≤ R) _ _ hs (by omega) (by omega) h0
    have ha : Supported (R+1) (F z) := fun i j h => space_support (hf z) i j (by omega)
    rw [← rect_eq ha,← gridL_apply]
    change gridL R y.1.val y.2.val ((step s)^[z.1.val] (lower A z.2.val)) = _
    rw [h1,← hgre,mul_sum]
    change _ = ∑ l, common t h R y.1.val y.2.val * mono B l y * g l
    exact sum_congr rfl fun l _ => by ring
  choose g hg using hrep
  exact ⟨F,D,g,hi,hf,hg⟩

theorem family_of_agreement (w : Wide p t B.card e J)
    (hh : h = 2*e-1) (hs : s = p-t+h) (hr : R = 2*J+4*e)
    (agree : Agreement B t e J) : Family B s R (2*h) J e := by
  have he := w.pos
  obtain ⟨Q,Z,hne,himage⟩ := start_of_agreement agree
    (by omega : h+J ≤ R) (by omega)
  exact family_of_start w hh hs hr Q Z hne himage

theorem pole_step (w : Wide p t B.card e J) : PoleStep B t e J := by
  intro h
  have he := w.pos
  rw [show 4*e-2 = 2*(2*e-1) by omega]
  exact family_of_agreement w rfl (by omega) rfl h
end Norm

variable {p e J : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
  {H : Subgroup (ZMod p)ˣ} {c : ZMod p → (ZMod p)ˣ}

theorem encoding (w : Window p (Nat.card H) B.card e J) :
    Encoding B (Nat.card H) e J :=
  Norm.encoding_of_poles w.pos (Norm.pole_step w.wide)

/-- Equation (1) in the wider window. The inequality is multiplied by
2J so that integer arithmetic handles negative brackets exactly. -/
theorem explicit_wide (A B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (hh : H ≠ ⊤) (hn : B.Nonempty)
    (he : 0 < e) (hb : B.card ≤ J) (ht : 100*J ≤ Nat.card H)
    (hw : 500*e*J ≤ B.card^2) :
    A.card*e*J ≤ 2*J*defect A B H c + 2*Nat.card H*e + 4*e*J + 4*J^2 := by
  have w : Wide p (Nat.card H) B.card e J :=
    ⟨proper_size H hh,he,card_pos.mpr hn,hb,ht,hw⟩
  exact Norm.wide_bound w (Norm.pole_step w)

/-- Theorem 1, equation (1), using the original cutoffs and hypotheses. -/
theorem theorem_one (A B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (hh : H ≠ ⊤) (hn : B.Nonempty)
    (he : 0 < e) (hb : B.card ≤ J) (ht : 100*J ≤ Nat.card H)
    (hw : 600*e*J ≤ B.card^2) :
    A.card*e*J ≤ 2*J*defect A B H c + 2*Nat.card H*e + 4*e*J + 4*J^2 := by
  have w : Window p (Nat.card H) B.card e J :=
    ⟨proper_size H hh,he,card_pos.mpr hn,hb,ht,hw⟩
  exact explicit_of_encoding w (encoding w)

/-- Theorem 1, quantitative consequence D ≥ (mn)²/(30000t). -/
theorem quantitative (A B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (hh : H ≠ ⊤)
    (hm : 500 ≤ A.card) (ht : A.card*B.card ≤ Nat.card H)
    (hs : 6000*Nat.card H ≤ A.card*B.card^2)
    (hc : 2000000*(Nat.card H)^2 ≤ A.card^3*B.card^2) :
    (A.card*B.card)^2 ≤ 30000*Nat.card H*defect A B H c :=
  quantitative_of_encoding hh hm ht hs hc (fun _ _ w => encoding w)

/-- The balanced range 20 t^(2/5) ≤ m=n ≤ sqrt t, cleared of roots. -/
theorem balanced (A B : Finset (ZMod p)) (H : Subgroup (ZMod p)ˣ)
    (c : ZMod p → (ZMod p)ˣ) (hh : H ≠ ⊤) (hn : B.Nonempty)
    (hm : A.card = B.card) (ht : B.card^2 ≤ Nat.card H)
    (hb : 20^5 * (Nat.card H)^2 ≤ B.card^5) :
    (A.card*B.card)^2 ≤ 30000*Nat.card H*defect A B H c := by
  obtain ⟨h1,h2,h3⟩ := balanced_parameters (card_pos.mpr hn) ht hb
  apply quantitative A B H c hh <;> rw [hm]
  · exact h1
  · rwa [← sq]
  · exact h2
  · exact h3
end Paley

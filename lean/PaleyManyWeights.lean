import PaleyAgreementLift
import PaleySeed

/-! Negative binomial weights in arbitrary dimension. All expressions use
polynomial coefficients in T and the common clearing power t+J. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

variable {J t e n : ℕ}

def diagonal (p d t n : ℕ) [Fact p.Prime] : Arr p d :=
  fun a => if wt a = n then C (∏ i, (t.multichoose (a i) : ZMod p)) else 0

def weight (t J n : ℕ) (v : Fin d → ZMod p) := test J v (diagonal p d t n)

theorem diagonal_mem (ht : 0 < t) (htp : t ≤ p) (hn : n < J) (hj : J ≤ p-t) :
    diagonal p d t n ∈ space p d (p-t) 1 J := by
  have he : diagonal p d t n =
      C ((-1 : ZMod p)^n) • layer (p-t) n (fun _ : Fin d => (1 : (ZMod p)[X])) := by
    funext a
    simp only [diagonal,Pi.smul_apply,smul_eq_mul,layer]
    split
    · rename_i ha
      have h (i : Fin d) := Norm.signed_choose ht htp ((wt_ge a i).trans (by omega : wt a ≤ p-t))
      simp only [h,coeffAt,eval_one,mul_one,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
        show ∑ i, a i = n from ha,map_mul]
    rw [mul_zero]
  rw [he]
  exact Submodule.smul_mem _ _ (layer_mem hn (by simp))

def reverseIndex (i : Tail d e) : V d := fun j => e-1-(i j).val

theorem reverse_wt (i : Tail d e) : wt (reverseIndex i) ≤ d*(e-1) :=
  (sum_le_card_nsmul _ _ (e-1) fun _ _ => Nat.sub_le _ _).trans (by simp)

theorem reverse_extra (v : Fin d → ZMod p) (i : Tail d e) :
    extra v (e-1) (reverseIndex i) = term p i v := by
  exact prod_congr rfl fun j _ => by rw [reverseIndex,Nat.sub_sub_self
    (show (i j).val ≤ e-1 by omega)]

theorem reverse_mem (ht : 0 < t) (htp : t ≤ p) (hn : n < J) (i : Tail d e)
    (he : 0 < e) (hp : p-t+(e-1) < p) (hj : J+d*(e-1) ≤ p-t) :
    move (reverseIndex i) (diagonal p d t n) ∈
    space p d (p-t+(e-1)) e (J+d*(e-1)) := by
  have h := move_mem (diagonal_mem ht htp hn (by omega : J ≤ p-t)) hp
    (b := reverseIndex i) (fun _ => Nat.sub_le _ _) (Nat.add_le_add_left (reverse_wt i) J) hj
  rwa [show 1+(e-1) = e by omega] at h

theorem reverse_test (v : Fin (m+1) → ZMod p) (i : Tail (m+1) e) (hn : n < J) (t : ℕ) :
    test (J+(m+1)*(e-1)) v (move (reverseIndex i) (diagonal p (m+1) t n)) =
      nodes v ^ (m*(e-1)) * (term p i v * weight t J n v) := by
  have hs : short J (diagonal p (m+1) t n) := fun a ha =>
    by rw [diagonal,ite_eq_right (by omega)]
  have hb : ∀ j, reverseIndex i j ≤ e-1 := fun _ => Nat.sub_le _ _
  rw [move_test v hs (fun j => (hb j).trans (by rw [Nat.succ_mul]; omega)),
    show (m+1)*(e-1) = e-1 + m*(e-1) by ring,
    extra_split v hb,reverse_extra,weight]
  ring


abbrev Data (p d e J : ℕ) [Fact p.Prime] := Fin J × Tail d e → (ZMod p)[X]

def cleared (t : ℕ) (z : Data p d e J) (v : Fin d → ZMod p) :=
  ∑ a, z a * (term p a.2 v * weight t J a.1.val v)

def initial (t : ℕ) (z : Data p d e J) : Arr p d :=
  ∑ a, z a • move (reverseIndex a.2) (diagonal p d t a.1.val)

theorem initial_test (t : ℕ) (z : Data p (m+1) e J) (v : Fin (m+1) → ZMod p) :
    test (J+(m+1)*(e-1)) v (initial t z) = nodes v ^ (m*(e-1)) * cleared t z v := by
  rw [initial,test_sum,cleared,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [reverse_test v a.2 a.1.isLt]
  ring

/-- The specialization needed by the auxiliary-polynomial argument.
There is an agreement with a polynomial nonzero somewhere on the grid. -/
def GridAgreement (B : Finset (ZMod p)) (t e J d : ℕ) :=
  ∃ z : Data p d e J, ∃ g ∈ images p d e,
    (∀ v : Fin d → ZMod p, (∀ i, v i ∈ B) → cleared t z v = nodes v ^ (t+J) * g v) ∧
    ∃ v : Fin d → ZMod p, (∀ i, v i ∈ B) ∧ g v ≠ 0

theorem grid_start {B : Finset (ZMod p)} (ha : GridAgreement B t e J (m+1))
    (ht : 0 < t) (htp : t ≤ p) (he : 0 < e)
    (hp : p-t+(e-1) < p) (hj : J+(m+1)*(e-1) ≤ p-t) :
    ∃ f : Arr p (m+1), agree B (p-t+(e-1)) e (J+(m+1)*(e-1))
      (m*(e-1)+(t+J)) f ∧ f ≠ 0 := by
  obtain ⟨z,g,hg,hz,v,hv,hne⟩ := ha
  refine ⟨initial t z,⟨?_,g,hg,?_⟩,?_⟩
  · exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
      (reverse_mem ht htp a.1.isLt a.2 he hp hj)
  · intro u hu
    rw [initial_test,hz u hu,pow_add _ (m*(e-1)),mul_assoc]
  intro hn
  have hh := initial_test t z v
  rw [hz v hv,hn] at hh
  have h0 : nodes v ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  apply mul_ne_zero (pow_ne_zero (m*(e-1)) h0) (mul_ne_zero (pow_ne_zero (t+J) h0) hne)
  rw [← hh]
  simp [test]

end
end Paley.Raise

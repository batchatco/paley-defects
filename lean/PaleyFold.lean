import PaleyRemainderCost
import PaleyDescent

/-! Remainders after the first variable in (13). -/
namespace Paley.Growing
open Finset Polynomial
noncomputable section
variable {p M l : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
  {V I : Type*} [AddCommGroup V] [Module (ZMod p) V]

def node (a : ZMod p) := X - C (-a)
def base (B : Finset (ZMod p)) := ∏ a ∈ B, node a
def zeta (p : ℕ) [Fact p.Prime] : (ZMod p)[X] := X - X^p

theorem base_monic (B : Finset (ZMod p)) : (base B).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem base_degree (B : Finset (ZMod p)) : (base B).natDegree = B.card := by
  rw [base,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp [node]

theorem base_dvd (B : Finset (ZMod p)) : base B ∣ zeta p := by
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (fun h => hab (neg_injective h))))
  · intro a _
    rw [node,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def]
    simp only [zeta,eval_sub,eval_X,eval_pow,ZMod.pow_card,sub_self]

theorem node_mod (u : ZMod p) (hm : M ≤ p) :
    node u ^ M ∣ zeta p - node u := by
  apply (pow_dvd_pow (node u) hm).trans
  have he : node u ^ p = X^p - C (-u) := by
    rw [node,sub_pow_char,← map_pow,ZMod.pow_card]
  rw [he,show zeta p - node u = -(X^p - C (-u)) by unfold zeta node; ring]
  exact dvd_neg.mpr (dvd_refl _)

def foldAt (C' : ℕ → I → V →ₗ[ZMod p] (ZMod p)[X]) (l : ℕ)
    (z : (ZMod p)[X]) (i : I) : V →ₗ[ZMod p] (ZMod p)[X] :=
  ∑ a ∈ range (l+1), (LinearMap.mulLeft (ZMod p) (z^(l-a))).comp (C' a i)

variable (C' : ℕ → I → V →ₗ[ZMod p] (ZMod p)[X])

def remAt (B : Finset (ZMod p)) (M l : ℕ) :=
  reduce (base B) M (foldAt C' l (zeta p))

theorem foldAt_apply (z : (ZMod p)[X]) (i : I) (v : V) :
    foldAt C' l z i v = ∑ a ∈ range (l+1), z^(l-a)*C' a i v := by
  simp only [foldAt,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply]

theorem rem_congr {u : ZMod p} (hu : u ∈ B) (hm : M ≤ p) (i : I) (v : V) :
    node u ^ M ∣ foldAt C' l (node u) i v - remAt C' B M l i v := by
  let y := foldAt C' l (zeta p) i v
  have h1 : node u ^ M ∣ y - foldAt C' l (node u) i v := by
    unfold y
    rw [foldAt_apply,foldAt_apply,← sum_sub_distrib]
    apply dvd_sum
    intro a _
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left ((node_mod u hm).trans (sub_dvd_pow_sub_pow _ _ _)) _
  have h2 : node u ^ M ∣ y - remAt C' B M l i v := by
    change node u ^ M ∣ y - y %ₘ base B ^ M
    rw [modByMonic_eq_sub_mul_div,sub_sub_cancel]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_prod_of_mem node hu) _) _
  simpa only [sub_sub_sub_cancel_left] using dvd_sub h2 h1

/-- A weight-h coefficient of the remainder retains the full g^h divisor.
For h ≥ M it is identically zero. -/
theorem rem_weight {i : I} {v : V} {h : ℕ}
    (ht : ∀ a, l < a+h → C' a i v = 0) :
    base B ^ h ∣ remAt C' B M l i v ∧ (M ≤ h → remAt C' B M l i v = 0) := by
  have hd : base B ^ h ∣ foldAt C' l (zeta p) i v := by
    rw [foldAt_apply]
    refine dvd_sum fun a _ => ?_
    by_cases ha : l < a+h
    · rw [ht a ha,mul_zero]; exact dvd_zero _
    exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd (base_dvd B) h).trans
      (pow_dvd_pow _ (by omega))) _
  have hz (hle : M ≤ h) : remAt C' B M l i v = 0 :=
    (modByMonic_eq_zero_iff_dvd ((base_monic B).pow M)).mpr
      ((pow_dvd_pow _ hle).trans hd)
  refine ⟨?_,hz⟩
  by_cases hh : M ≤ h
  · rw [hz hh]; exact dvd_zero _
  exact reduce_dvd (by omega : h ≤ M) hd
end
end Paley.Growing

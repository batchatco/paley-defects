import PaleyManyLocal

/-! Coefficient recurrence with generators indexed by subsets of the coordinates. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

def mon (a : V d) (v : Fin d → ZMod p) : (ZMod p)[X] :=
  C (∏ i, v i ^ a i)

def generator (p t J n : ℕ) [Fact p.Prime] (a : V d) : Values p d :=
  fun v => mon a v * weight t J n v

def bump (a : V d) (S : Finset (Fin d)) : V d :=
  fun i => a i + if i ∈ S then 1 else 0

def psi (v : Fin d → ZMod p) : (ZMod p)[X][X] :=
  ∏ i, (C (node (v i)) - X)

def restPoly (p : ℕ) [Fact p.Prime] (S : Finset (Fin d)) : (ZMod p)[X][X] :=
  ∏ _i ∈ univ \ S, (C X - X)

theorem rest_full (p d k : ℕ) [Fact p.Prime] :
    (restPoly p (univ : Finset (Fin d))).coeff k = if k = 0 then 1 else 0 := by
  simp [restPoly,coeff_one]

theorem bump_mon (a : V d) (v : Fin d → ZMod p) (S : Finset (Fin d)) :
    mon (bump a S) v = mon a v * C (∏ i ∈ S, v i) := by
  simp only [mon,bump,pow_add,prod_mul_distrib,← map_mul]
  congr 2
  rw [← prod_subset (subset_univ S) (f := fun i => v i ^ (if i ∈ S then 1 else 0))
    (by intro i _ hi; simp [hi])]
  exact prod_congr rfl fun i hi => by simp [hi]

theorem psi_coeff (v : Fin d → ZMod p) (k : ℕ) :
    (psi v).coeff k = ∑ S ∈ (univ : Finset (Fin d)).powerset,
      C (∏ i ∈ S, v i) * (restPoly p S).coeff k := by
  have he (i : Fin d) : C (node (v i)) - (X : (ZMod p)[X][X]) =
      C (C (v i)) + (C X - X) := by
    rw [node,map_sub,map_neg,map_neg]; ring
  simp only [psi,he,prod_add,finsetSum_coeff,← map_prod,coeff_C_mul,restPoly]

abbrev Steps (d : ℕ) := (ℕ × ℕ) × Finset (Fin d)
def steps (d n : ℕ) : Finset (Steps d) := (antidiagonal n) ×ˢ univ.powerset
def top (d n : ℕ) : Steps d := ((0,n),univ)
def scalar (p t : ℕ) [Fact p.Prime] (x : Steps d) : (ZMod p)[X] :=
  (restPoly p x.2).coeff x.1.1 * (↑x.1.2 + (t : (ZMod p)[X]) * ↑x.1.1)

theorem step_sum (ht : 0 < t) (hn : n < J) (a : V d) :
    ∑ x ∈ steps d n, scalar p t x • generator p t J x.1.2 (bump a x.2) = 0 := by
  funext v
  have hh : relation t J (psi v) (productW t J v) :=
    product_relation ht J (fun i => node (v i)) univ
  have h := relation_eq hh hn
  rw [steps,sum_product]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,generator,scalar,bump_mon,Pi.zero_apply]
  have h0 := congrArg (fun q => mon a v * q) h
  simp only [mul_zero] at h0
  refine Eq.trans ?_ h0
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [productW_coeff,psi_coeff,Finset.sum_mul,Finset.sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end Paley.Raise

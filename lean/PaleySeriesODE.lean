import PaleyFifteen

/-! Finite generating polynomials for the multivariate cleared weights.
The indeterminate here is the generating variable, distinct from T. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ} [Fact p.Prime]

section
variable {K : Type*} [CommRing K]

def truncW (t J : ℕ) (u : K) : K[X] :=
  ∑ i ∈ range J, C (Rec.single t J i u) * X^i

theorem trunc_coeff (t : ℕ) (u : K) (hn : n < J) :
    (truncW t J u).coeff n = Rec.single t J n u := by
  simp [truncW,finsetSum_coeff,hn]

def theta (F : K[X]) := X * derivative F

theorem theta_coeff (F : K[X]) (n : ℕ) : (theta F).coeff n = F.coeff n * n := by
  cases n with
  | zero => simp [theta]
  | succ n => rw [theta,coeff_X_mul,coeff_derivative,Nat.cast_succ]

def relation (t J : ℕ) (P F : K[X]) :=
  X^J ∣ P * theta F + (t : K[X]) * theta P * F

theorem one_relation (ht : 0 < t) (J : ℕ) (u : K) :
    relation t J (C u-X) (truncW t J u) := by
  have hh : theta (C u-X) = -X := by simp [theta]
  rw [relation,hh,sub_mul,mul_neg,neg_mul,mul_assoc (t : K[X]),
    ← map_natCast (C : K →+* K[X]) t,X_pow_dvd_iff]
  intro i hi
  rw [coeff_add,coeff_sub,coeff_C_mul,theta_coeff,coeff_neg,coeff_C_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul,coeff_X_mul,theta_coeff,trunc_coeff _ _ hi,trunc_coeff _ _ (by omega)]
    have h := Rec.single_step ht (show i < J by omega) u
    rw [Nat.cast_add t] at h
    linear_combination h

theorem relation_mul {P Q F G : K[X]} (hf : relation t J P F)
    (hg : relation t J Q G) : relation t J (P*Q) (F*G) := by
  have he : P*Q*theta (F*G) + (t : K[X])*theta (P*Q)*(F*G) =
      (P*theta F + (t : K[X])*theta P*F)*(Q*G) + (Q*theta G + (t : K[X])*theta Q*G)*(P*F) := by
    simp only [theta,derivative_mul]; ring
  rw [relation,he]
  exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left hg _)

theorem product_relation (ht : 0 < t) (J : ℕ) (u : Fin d → K) (S : Finset (Fin d)) :
    relation t J (∏ i ∈ S, (C (u i)-X)) (∏ i ∈ S, truncW t J (u i)) := by
  induction S using Finset.induction_on with
  | empty => simp [relation,theta]
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact relation_mul (one_relation ht J _) ih

theorem relation_eq {P F : K[X]} (h : relation t J P F) (hn : n < J) :
    ∑ x ∈ antidiagonal n, P.coeff x.1 * F.coeff x.2 * (↑x.2 + (t : K)*↑x.1) = 0 := by
  have he := X_pow_dvd_iff.mp h n hn
  rw [coeff_add,← map_natCast (C : K →+* K[X]) t,mul_assoc (C _),coeff_C_mul,
    coeff_mul,coeff_mul,mul_sum,← sum_add_distrib] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro i _
  rw [theta_coeff,theta_coeff]
  ring
end

end
end Paley.Raise

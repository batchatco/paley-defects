import PaleyManyWeights

/-! The initial grid nullity estimate (15), with explicit finite
hypotheses on the parameters and a stronger count of translates. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d R s E h m : ℕ} [Fact p.Prime]

variable {B : Finset (ZMod p)} {t e J : ℕ}

theorem initial_from_array (hd : 1 ≤ d) {z : Data p d e J}
    (hn : initial t z ≠ 0) (hg : ∃ g ∈ images p d e,
      ∀ v, (∀ i, v i ∈ B) → cleared t z v = nodes v ^ (t+J) * g v)
    (htp : t ≤ p) (he : 0 < e) (hl : e ≤ E) (hu : E ≤ t)
    (hR : 2*J+d*E ≤ p-t) :
    (J+d+(E-e)+1)*(E-e+1)^(d-1) ≤
      muDim B (p-t+(E-1)) E d (2*J+d*E) + E^d := by
  obtain ⟨m,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
  have hj : J+(m+1)*(e-1) ≤ p-t := by
    have := Nat.mul_le_mul_left (m+1) (show e-1 ≤ E by omega)
    omega
  obtain ⟨g,hg,hz⟩ := hg
  have hf : agree B (p-t+(e-1)) e (J+(m+1)*(e-1))
      (m*(e-1)+(t+J)) (initial t z) := by
    refine ⟨?_,g,hg,?_⟩
    · exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
        (reverse_mem (by omega) htp a.1.isLt a.2 he (by omega) hj)
    · intro u hu
      rw [initial_test,hz u hu,pow_add _ (m*(e-1)),mul_assoc]
  have hc : ((p-t+(e-1) : ℕ) : (ZMod p)[X]) + ↑(m*(e-1)+(t+J)) =
      ↑(J+(m+1)*(e-1) : ℕ) := by
    rw [← Nat.cast_add,show p-t+(e-1)+(m*(e-1)+(t+J)) = p+(J+(m+1)*(e-1)) by
      rw [Nat.succ_mul];omega]
    rw [Nat.cast_add p,← map_natCast (C : ZMod p →+* (ZMod p)[X]) p,
      ZMod.natCast_self,map_zero,zero_add]
  have hw : J+(m+1)*(e-1)+(J+(m+1))+(m+1)*(E-e) ≤ 2*J+(m+1)*E := by
    have hh : E = (e-1)+1+(E-e) := by omega
    conv_rhs => rhs; rhs; rw [hh]
    ring_nf
    omega
  have h := agreement_lift hf hn hc (h := E-e) (by omega) hw (by omega)
  rwa [show p-t+(e-1)+(E-e)=p-t+(E-1) by omega, Nat.add_sub_of_le hl] at h

theorem initial_bound (hd : 1 ≤ d) (ha : GridAgreement B t e J d)
    (htp : t ≤ p) (he : 0 < e) (hl : e ≤ E) (hu : E ≤ t)
    (hR : 2*J+d*E ≤ p-t) :
    (J+d+(E-e)+1)*(E-e+1)^(d-1) ≤
      muDim B (p-t+(E-1)) E d (2*J+d*E) + E^d := by
  obtain ⟨z,g,hg,hz,v,hv,hne⟩ := ha
  refine initial_from_array hd (z := z) ?_ ⟨g,hg,hz⟩ htp he hl hu hR
  obtain ⟨m,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
  intro hn
  have hh := initial_test t z v
  rw [hz v hv,hn] at hh
  have h0 : nodes v ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  apply mul_ne_zero (pow_ne_zero (m*(e-1)) h0) (mul_ne_zero (pow_ne_zero (t+J) h0) hne)
  rw [← hh]
  simp [test]

theorem initial_count (hd : 1 ≤ d) (ha : GridAgreement B t e J d)
    (htp : t ≤ p) (he : 0 < e) (hl : e ≤ E) (hu : E ≤ t)
    (hR : 2*J+d*E ≤ p-t) :
    J*(E-e+1)^(d-1) ≤ muDim B (p-t+(E-1)) E d (2*J+d*E) + E^d :=
  (Nat.mul_le_mul_right _ (show J ≤ J+d+(E-e)+1 by omega)).trans
    (initial_bound hd ha htp he hl hu hR)

theorem power_half (he : 0 < E) (h : 2*d*e ≤ E) :
    E^(d-1) ≤ 2*(E-e+1)^(d-1) := by
  have hl := power_loss E e (d-1)
  have hm : 2*((d-1)*E^(d-1)*e) ≤ E*E^(d-1) := by
    calc
      _ = 2*(d-1)*e*E^(d-1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right e
        (Nat.mul_le_mul_left 2 (Nat.sub_le d 1))).trans h)
  apply Nat.le_of_mul_le_mul_left _ he
  have hh := Nat.mul_le_mul_left E (Nat.pow_le_pow_left (show E-e ≤ E-e+1 by omega) (d-1))
  rw [mul_left_comm E 2]
  omega

theorem initial_fraction (hd : 1 ≤ d) (hE : 0 < E) (he : 2*d*e ≤ E)
    (hj : 8*E ≤ J) (hr : d*E ≤ J) {u : ℕ}
    (hc : J*(E-e+1)^(d-1) ≤ u + E^d) :
    (2*J+d*E)*E^(d-1) ≤ 8*u := by
  have hw := Nat.mul_le_mul_left J (power_half hE he)
  rw [mul_left_comm J 2] at hw
  have hv := Nat.mul_le_mul_right (E^(d-1)) hj
  rw [mul_assoc,← pow_succ', Nat.sub_add_cancel hd] at hv
  have ht := Nat.mul_le_mul_right (E^(d-1)) hr
  rw [add_mul,mul_assoc]
  omega


/-- A finite sufficient condition for the second inequality of (15).
The scheduled E = 2de and J with dE ≤ J and 8E ≤ J give a fraction
at least 1/8, so any smaller positive starting fraction works as well. -/
theorem equation15 (hd : 1 ≤ d) (ha : GridAgreement B t e J d)
    (htp : t ≤ p) (he : 0 < e) (hl : e ≤ E) (hu : E ≤ t)
    (hR : 2*J+d*E ≤ p-t) (hs : 2*d*e ≤ E) (hj : 8*E ≤ J) (hr : d*E ≤ J)
    {θ : ℝ} (hθ : θ ≤ 1/8) :
    J*(E-e+1)^(d-1) ≤ muDim B (p-t+(E-1)) E d (2*J+d*E) + E^d ∧
    θ * (↑(2*J+d*E : ℕ) : ℝ) * (E : ℝ)^(d-1) ≤
      (muDim B (p-t+(E-1)) E d (2*J+d*E) : ℝ) := by
  have hc := initial_count hd ha htp he hl hu hR
  refine ⟨hc,?_⟩
  have hh := initial_fraction hd (he.trans_le hl) hs hj hr hc
  have hreal : (↑(2*J+d*E : ℕ) : ℝ)*(E : ℝ)^(d-1) ≤
      8 * (muDim B (p-t+(E-1)) E d (2*J+d*E) : ℝ) := by exact_mod_cast hh
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right hθ (by positivity)).trans ?_
  linarith only [hreal]

end
end Paley.Raise

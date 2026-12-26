import PaleyMultiplicity

/-! A linear CRT isomorphism for the thickened grid. Used with centers
-u in Section 5 and (by negating labels) a in Section 3. -/
namespace Paley
open Polynomial Finset Module
variable {K : Type*} [Field K]

noncomputable def jetsAt (B : Finset K) (M : ℕ) :
    K[X] →ₗ[K] (B → Fin M → K) :=
  LinearMap.pi fun u => LinearMap.pi fun j =>
    (lcoeff K j.val).comp (taylor (-u.val))

theorem jetsAt_zero {B : Finset K} {M : ℕ} {f : K[X]} :
    jetsAt B M f = 0 ↔ ∀ u ∈ B, (X - C (-u))^M ∣ f := by
  simp only [jetsAt,funext_iff,LinearMap.pi_apply, LinearMap.comp_apply,
    lcoeff_apply,Pi.zero_apply,X_sub_C_pow_dvd_iff,X_pow_dvd_iff,taylor_apply]
  exact ⟨fun h u hu j hj => h ⟨u,hu⟩ ⟨j,hj⟩,fun h u j => h u u.property j j.isLt⟩

noncomputable def jetEquiv (B : Finset K) (M : ℕ) :
    degreeLT K (B.card*M) ≃ₗ[K] (B → Fin M → K) := by
  refine LinearEquiv.ofInjectiveOfFinrankEq
    ((jetsAt B M).comp (degreeLT K (B.card*M)).subtype) ?_ ?_
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f h
    apply Subtype.ext
    change f.val = 0
    by_contra hn
    have hd := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp f.property)
    exact hd.not_ge (multiplicity_budget B hn (jetsAt_zero.mp h))
  · rw [(degreeLTEquiv K _).finrank_eq,finrank_pi,finrank_pi_fintype]
    simp

noncomputable def interpolate (B : Finset K) (M : ℕ) :
    (B → K[X]) →ₗ[K] K[X] :=
  (degreeLT K (B.card*M)).subtype.comp ((jetEquiv B M).symm.toLinearMap.comp
    (LinearMap.pi fun u => LinearMap.pi fun j =>
      ((lcoeff K j.val).comp (taylor (-u.val))).comp (LinearMap.proj u)))

theorem interpolate_degree (B : Finset K) (M : ℕ) (f : B → K[X]) :
    (interpolate B M f).degree < ↑(B.card*M) :=
  mem_degreeLT.mp ((jetEquiv B M).symm (fun u j =>
    (taylor (-u.val) (f u)).coeff j.val)).property

theorem interpolate_spec (B : Finset K) (M : ℕ) (f : B → K[X]) (u : B) :
    (X - C (-u.val))^M ∣ interpolate B M f - f u := by
  let y : B → Fin M → K := fun v j => (taylor (-v.val) (f v)).coeff j.val
  have he : jetsAt B M (interpolate B M f) = y :=
    (jetEquiv B M).apply_symm_apply y
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff,map_sub]
  intro i hi
  rw [coeff_sub,sub_eq_zero]
  exact congrFun (congrFun he u) ⟨i,hi⟩

/-- The high coefficients detect the strict degree cutoff, including
the zero polynomial. -/
theorem drop_top {D k : ℕ} {f : K[X]} (hk : k < D) (hd : f.degree < ↑D)
    (hh : ∀ i : Fin k, f.coeff (D-k+i.val) = 0) :
    f.natDegree + k < D := by
  by_cases hf : f = 0
  · simpa [hf] using hk
  have ht := (natDegree_lt_iff_degree_lt hf).mpr hd
  by_contra! hn
  have he := hh ⟨f.natDegree-(D-k),by omega⟩
  dsimp only at he
  rw [show D-k+(f.natDegree-(D-k)) = f.natDegree by omega,coeff_natDegree] at he
  exact (leadingCoeff_ne_zero.mpr hf) he
end Paley

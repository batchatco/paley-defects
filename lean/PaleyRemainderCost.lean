import PaleyFiltered

/-! Both dimension charges for the smaller grid in (13). -/
namespace Paley.Growing
open Module Polynomial Finset
noncomputable section
variable {F K I V : Type*} [Field F] [Field K] [AddCommGroup V] [Module F V]

def reduce (g : F[X]) (M : ℕ) (C : I → V →ₗ[F] F[X]) (i : I) :
    V →ₗ[F] F[X] := (modByMonicHom (g^M)).comp (C i)

theorem reduce_degree {g : F[X]} (hg : g.Monic) (M : ℕ) (C : I → V →ₗ[F] F[X])
    (i : I) (v : V) : (reduce g M C i v).degree < ↑(g.natDegree*M) := by
  have hd := degree_modByMonic_lt (C i v) (hg.pow M)
  rw [degree_eq_natDegree (hg.pow M).ne_zero,natDegree_pow,mul_comm M] at hd
  exact hd

theorem reduce_dvd {g : F[X]} {M h : ℕ} (hh : h ≤ M)
    {C : I → V →ₗ[F] F[X]} {i : I} {v : V} (hd : g^h ∣ C i v) :
    g^h ∣ reduce g M C i v := by
  simp only [reduce,LinearMap.comp_apply,modByMonicHom_apply,modByMonic_eq_sub_mul_div]
  exact dvd_sub hd (dvd_mul_of_dvd_left (pow_dvd_pow _ hh) _)

theorem reduce_zero {g : F[X]} (hg : g.Monic) {M : ℕ}
    {C : I → V →ₗ[F] F[X]} {v : V} :
    (∀ i, reduce g M C i v = 0) ↔ (∀ i, g^M ∣ C i v) := by
  simp only [reduce,LinearMap.comp_apply,modByMonicHom_apply,
    modByMonic_eq_zero_iff_dvd (hg.pow M)]

/-- Top coefficient tests. Their range is in D copies of the normalized
ground-field space, which can be much smaller than the monomial box. -/
def tops (R : I → V →ₗ[F] F[X]) (U : Submodule F (I → F))
    (hc : ∀ v j, (fun i => (R i v).coeff j) ∈ U) (L D : ℕ) : V →ₗ[F] (Fin D → U) :=
  LinearMap.pi fun j => (LinearMap.pi fun i =>
    (lcoeff F (L-D+j.val)).comp (R i)).codRestrict U (fun v => hc v _)

theorem low_of_tops {R : I → V →ₗ[F] F[X]} {U : Submodule F (I → F)}
    {hc : ∀ v j, (fun i => (R i v).coeff j) ∈ U} {L D : ℕ}
    (hd : ∀ i v, (R i v).degree < ↑L)
    {v : V} (hv : v ∈ LinearMap.ker (tops R U hc L D)) (i : I) :
    (R i v).degree < ↑(L-D) := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  by_cases h : j < L
  · let l : Fin D := ⟨j-(L-D),by omega⟩
    have he : (R i v).coeff (L-D+l.val) = 0 :=
      congrFun (congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hv) l)) i
    rwa [show L-D+l.val = j by dsimp [l]; omega] at he
  exact (degree_lt_iff_coeff_zero _ _).mp (hd i v) j (by omega)

variable [Fintype I] [FiniteDimensional F V]

theorem remainder_cost (φ : F[X] →+* K) (hinj : Function.Injective φ)
    (w : I → ℕ) (g : F[X]) (hg : g ≠ 0) (M D : ℕ)
    (U : Submodule F (I → F)) (W : Submodule K (I → K))
    (R : I → V →ₗ[F] F[X])
    (hc : ∀ v j, (fun i => (R i v).coeff j) ∈ U)
    (hd : ∀ i v, (R i v).degree < ↑(g.natDegree*M))
    (hv : ∀ i v, g^(w i) ∣ R i v)
    (hw : ∀ v, (∀ i, (R i v).degree < ↑(g.natDegree*M-D)) →
      (fun i => φ (R i v)) ∈ W) :
    finrank F V ≤ D*finrank F U + g.natDegree * weight W w M +
      finrank F (LinearMap.ker (LinearMap.pi R)) := by
  let top := tops R U hc (g.natDegree*M) D
  let L := (LinearMap.pi R).domRestrict (LinearMap.ker top)
  have ht := (LinearMap.range top).finrank_le
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  let A := LinearMap.range L
  let C : I → A →ₗ[F] F[X] := fun i => (LinearMap.proj i).comp A.subtype
  have ha : finrank F A ≤ g.natDegree * weight W w M := by
    apply weighted_count φ hinj w g hg M W C
    · intro v h
      exact Subtype.ext (funext h)
    · rintro ⟨_,v,rfl⟩
      exact hw v.val (low_of_tops hd v.property)
    · rintro i ⟨_,v,rfl⟩
      exact hd i v.val
    · rintro i ⟨_,v,rfl⟩
      exact hv i v.val
  let f : LinearMap.ker L →ₗ[F] LinearMap.ker (LinearMap.pi R) :=
    ((LinearMap.ker top).subtype.comp (LinearMap.ker L).subtype).codRestrict _
      (fun v => v.property)
  have hi : Function.Injective f := fun _ _ he =>
    by
      have h := congrArg Subtype.val he
      exact Subtype.ext (Subtype.ext h)
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  rw [← top.finrank_range_add_finrank_ker,← L.finrank_range_add_finrank_ker,← add_assoc]
  exact Nat.add_le_add (Nat.add_le_add ht ha) hk

end
end Paley.Growing

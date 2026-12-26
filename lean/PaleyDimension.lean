import PaleyGridBase

/-! The separate-degree dimension estimate before (13). The first
variable is indexed by none and the others by some i. -/
namespace Paley.Growing
open Module MvPolynomial Finset
noncomputable section
variable {σ F : Type*} [Fintype σ] [Field F] {E R p s k : ℕ} [Fact p.Prime]

def boxSpace (σ F : Type*) [Fintype σ] [Field F] (E : ℕ) :=
  Submodule.span F (Set.range (boxMon F : Box σ E → MvPolynomial σ F))

instance boxFinite : FiniteDimensional F (boxSpace σ F E) := by
  classical
  exact FiniteDimensional.span_of_finite F (Set.finite_range _)

theorem box_dimension : finrank F (boxSpace σ F E) = E^Fintype.card σ := by
  classical
  have hi : LinearIndependent F (boxMon F : Box σ E → MvPolynomial σ F) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    let e (a : Box σ E) := Finsupp.equivFunOnFinite.symm (fun j => (a j).val)
    have hinj : Function.Injective e := by
      intro a b h
      exact coords_inj (Finsupp.equivFunOnFinite.symm.injective h)
    have he := congrArg (fun f : MvPolynomial σ F => f.coeff (e i)) hw
    rw [coeff_sum,sum_eq_single_of_mem i (mem_univ _)] at he
    · simpa [boxMon,e,coeff_smul,coeff_monomial] using he
    · intro j _ hj
      rw [coeff_smul,boxMon,coeff_monomial,ite_eq_right (hinj.ne hj),smul_zero]
  rw [boxSpace,finrank_span_eq_card hi]
  simp

theorem box_mem {f : MvPolynomial σ F} (h : ∀ a ∈ f.support, ∀ i, a i < E) :
    f ∈ boxSpace σ F E := by
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  let v : Box σ E := fun i => ⟨a i,h a ha i⟩
  have hv : boxMon F v ∈ boxSpace σ F E := Submodule.subset_span ⟨v,rfl⟩
  have hh := (boxSpace σ F E).smul_mem (f.coeff a) hv
  rw [MvPolynomial.smul_eq_C_mul,boxMon,C_mul_monomial,mul_one,
    show Finsupp.equivFunOnFinite.symm (fun i => (v i).val) = a from
      Finsupp.equivFunOnFinite.symm_apply_apply a] at hh
  exact hh

theorem plane_times (a : F) (u : boxSpace σ F (E-1)) (hE : 1 ≤ E) :
    plane σ a * u.val ∈ boxSpace σ F E := by
  classical
  have h := u.property
  unfold boxSpace at h
  generalize u.val = f at h ⊢
  induction h using Submodule.span_induction with
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hf hg => rw [mul_add]; exact Submodule.add_mem _ hf hg
  | smul c _ _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hf
  | mem f hf =>
    obtain ⟨t,rfl⟩ := hf
    apply box_mem
    intro m hm i
    have hd : degreeOf i (boxMon F t) ≤ (t i).val := by
      apply degreeOf_le_iff.mpr
      intro z hz
      have he := mem_singleton.mp (support_monomial_subset hz)
      rw [he]
      exact le_rfl
    have he := degreeOf_le_iff.mp (degreeOf_mul_le i (plane σ a) (boxMon F t)) m hm
    rw [degree_plane] at he
    omega

def multiplyPlanes (σ F : Type*) [Fintype σ] [Field F] (R : ℕ) (hE : 1 ≤ E) :
    (Fin R → boxSpace (Option σ) F (E-1)) →ₗ[F] (Fin R → boxSpace (Option σ) F E) :=
  { toFun := fun v q => ⟨plane (Option σ) (q.val : F) * (v q).val,
      plane_times (E := E) (q.val : F) (v q) hE⟩
    map_add' := by
      intro x y
      funext q
      exact Subtype.ext (mul_add _ _ _)
    map_smul' := by
      intro c x
      funext q
      exact Subtype.ext (mul_smul_comm _ _ _) }

theorem multiply_injective (hE : 1 ≤ E) :
    Function.Injective (multiplyPlanes σ F R hE) := by
  intro v w he
  funext q
  exact Subtype.ext (mul_left_cancel₀ (plane_ne (none : Option σ) (q.val : F))
    (congrArg Subtype.val (congrFun he q)))

def indexPoint (p : ℕ) [Fact p.Prime] (a : ℕ) (i : Box σ R) : Option σ → ZMod p
  | none => ↑a
  | some t => ↑(i t).val

def decode (p s R E : ℕ) [Fact p.Prime] (σ : Type*) [Fintype σ] :
    (Fin R → boxSpace (Option σ) (ZMod p) E) →ₗ[ZMod p] (ℕ → Box σ R → ZMod p) :=
  LinearMap.pi fun a => LinearMap.pi fun i =>
    if h : a+size i < R then
      (bin p s i * ↑(s.choose a)) •
      ((aeval (indexPoint p a i)).toLinearMap.comp
        ((boxSpace _ _ _).subtype.comp (LinearMap.proj ⟨_,h⟩)))
    else 0

theorem decode_apply (f : Fin R → boxSpace (Option σ) (ZMod p) E)
    (a : ℕ) (i : Box σ R) (h : a+size i < R) :
    decode p s R E σ f a i = bin p s i * ↑(s.choose a) *
      eval (indexPoint p a i) (f ⟨_,h⟩).val := by
  simp only [decode,LinearMap.pi_apply,dite_eq_left h,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,Submodule.subtype_apply,smul_eq_mul]
  rw [AlgHom.toLinearMap_apply,MvPolynomial.aeval_eq_eval]

theorem decode_range : largeSpace p s R E σ ≤ LinearMap.range (decode p s R E σ) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  let v : Box (Option σ) E := fun i => match i with
    | none => t.2.1
    | some j => t.2.2 j
  let y : boxSpace (Option σ) (ZMod p) E := ⟨boxMon (ZMod p) v,Submodule.subset_span ⟨v,rfl⟩⟩
  refine ⟨fun q => if q = t.1 then y else 0,?_⟩
  funext a i
  by_cases h : a+size i < R
  · rw [decode_apply _ _ _ h,atom]
    by_cases he : a+size i = t.1.val
    · rw [ite_eq_left he,ite_eq_left (Fin.ext he)]
      dsimp only [y,boxMon]
      rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
      simp only [
        Finsupp.equivFunOnFinite_symm_apply_apply,Fintype.prod_option,v,indexPoint,powers]
      ring
    · rw [ite_eq_right he,ite_eq_right (fun h => he (congrArg Fin.val h))]
      simp
  simp [decode,h,atom,show a+size i ≠ t.1.val by omega]

theorem decode_kernel (hE : 1 ≤ E) :
    LinearMap.range (multiplyPlanes σ (ZMod p) R hE) ≤ LinearMap.ker (decode p s R E σ) := by
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext a i
  by_cases h : a+size i < R
  · rw [decode_apply _ _ _ h]
    have he : eval (indexPoint p a i) (plane (Option σ) (↑(a+size i) : ZMod p)) = 0 := by
      simp only [plane,map_sub,map_add,map_sum,eval_X,eval_C,Fintype.sum_option,indexPoint,
        size,total,coords,Nat.cast_add,Nat.cast_sum,sub_self]
    change _ * eval _ (plane _ (↑(a+size i) : ZMod p) * _) = _
    rw [map_mul,he,zero_mul,mul_zero]
    rfl
  simp [decode,h]

theorem dimension_bound (hE : 1 ≤ E) :
    dimension p s R E σ ≤ R*(E^(Fintype.card σ+1)-(E-1)^(Fintype.card σ+1)) := by
  have hd := (decode p s R E σ).finrank_range_add_finrank_ker
  have hr := Submodule.finrank_mono (decode_range (p := p) (s := s) (R := R) (E := E) (σ := σ))
  have hk := Submodule.finrank_mono (decode_kernel (p := p) (s := s) (R := R) (σ := σ) hE)
  rw [LinearMap.finrank_range_of_inj (multiply_injective hE)] at hk
  simp only [finrank_pi_fintype,box_dimension,Fintype.card_option,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at hd hk
  unfold dimension
  rw [Nat.mul_sub]
  omega

theorem aDim_bound (hk : 0 < k) (hE : 1 ≤ E) :
    aDim p s E k R ≤ R*(E^k-(E-1)^k) ∧
    R*(E^k-(E-1)^k) ≤ k*R*E^(k-1) := by
  have h := dimension_bound (σ := Fin (k-1)) (p := p) (s := s) (R := R) hE
  rw [Fintype.card_fin,Nat.sub_add_cancel hk] at h
  refine ⟨h,?_⟩
  have hle : E^k ≤ (E-1)^k + k*E^(k-1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < E from hE)
    have hh := power_loss E 1 k
    have he : E * E^(k-1) = E^k := by rw [← pow_succ',Nat.sub_add_cancel hk]
    linarith only [hh,congrArg (fun n => k*n) he]
  rw [mul_comm k R,mul_assoc]
  exact Nat.mul_le_mul_left R (by omega)
end
end Paley.Growing

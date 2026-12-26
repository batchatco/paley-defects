import PaleyReindex

/-! Inequality (13) with the same dimension and nullity functions on
both sides, for arbitrary dimension k = m + 2. -/
namespace Paley.Growing
open Module Finset Polynomial Matrix
noncomputable section
variable {p s R M j E m L N P A : ℕ} [Fact p.Prime]

theorem mu_trim (B : Finset (ZMod p)) (hM : M ≤ R) (hj : j ≤ M) :
    smallerMu B s R M E (Fin (m+1)) j ≤ mu B s j E (Fin m) := by
  let τ := basisTags p s j E (Fin m)
  let W := below (kernel B coords M (smallSpace p s R M E (Fin (m+1)))) (total coords) j
  let Z := LinearMap.ker ((matrix B τ s).map (embed p)).mulVecLin
  let h := hj.trans hM
  let f := (trim m h (K := Rat p)).domRestrict W
  let g := (assemble p s τ).domRestrict Z
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y he
    exact Subtype.ext (trim_zero h y.val y.property.2 he)
  have hs : LinearMap.range f ≤ LinearMap.range g := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun (Rat p)).mp
      (trim_extend h y.property.1.1)
    have he : assemble p s τ v = trim m h y.val := by
      rw [assemble,Fintype.linearCombination_apply]
      exact hv
    have hz : v ∈ Z := matrix_zero B τ h hj y.val y.property.2 y.property.1.2 he
    exact ⟨⟨v,hz⟩,he⟩
  change finrank (Rat p) W ≤ finrank (Rat p) Z
  rw [← LinearMap.finrank_range_of_inj hf]
  exact (Submodule.finrank_mono hs).trans g.finrank_range_le

/-- Use a positive dimension k, splitting off the first index in the
coefficient and grid matrices. The zero-dimensional branch is unused. -/
def aDim (p s E k R : ℕ) [Fact p.Prime] := dimension p s R E (Fin (k-1))
def muDim (B : Finset (ZMod p)) (s E k R : ℕ) := mu B s R E (Fin (k-1))

/-- Strengthened equation (13). L is the manuscript's F, b = 2E−2,
and A is the last tested slice. The coefficient of the first cost is
one. The conclusion is in the naturals with all denominators cleared. -/
theorem descent (B : Finset (ZMod p)) {k : ℕ} (hk : 2 ≤ k)
    (hs : R < s) (hp : s+R < p) (hP : P+(2*E-2) < p)
    (hb : (k-1)*(2*E-2) < B.card) (hL : 0 < L) (ha : A ≤ 2*E-2)
    (hw : L+2*N+(k-1)*(2*E-2) ≤ M) (hM : M < R)
    (hroot : (A+1)*(P+A) < (B.card-A)*(N-A)) :
    (P+1)*muDim B s E k R ≤ k*R*aDim p s E k R + ((R+L-1)/L)*
      ((k-1)*M*aDim p s E (k-1) M +
       B.card * (∑ j ∈ range M, muDim B s E (k-1) (j+1)) +
       L*(P+1)*(2*E-2-A)^(k-1)) := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  apply (thirteen_sharp B (show 0 < m+1 by omega) hs hp hP hb hL ha hw hM hroot).trans
  unfold muDim aDim
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (dim_trim hM.le)
  · exact Nat.mul_le_mul_left _ (sum_le_sum fun j hj =>
      mu_trim B hM.le (mem_range.mp hj))

theorem equation13 (B : Finset (ZMod p)) {k : ℕ} (hk : 2 ≤ k)
    (hs : R < s) (hp : s+R < p) (hP : P+(2*E-2) < p)
    (hb : (k-1)*(2*E-2) < B.card) (hL : 0 < L) (ha : A ≤ 2*E-2)
    (hw : L+2*N+(k-1)*(2*E-2) ≤ M) (hM : M < R)
    (hroot : (A+1)*(P+A) < (B.card-A)*(N-A)) :
    (P+1)*muDim B s E k R ≤ k*R*aDim p s E k R + ((R+L-1)/L)*
      (2*(k-1)*M*aDim p s E (k-1) M +
       B.card * (∑ j ∈ range M, muDim B s E (k-1) (j+1)) +
       L*(P+1)*(2*E-2-A)^(k-1)) := by
  apply (descent B hk hs hp hP hb hL ha hw hM hroot).trans
  gcongr
  omega
end
end Paley.Growing

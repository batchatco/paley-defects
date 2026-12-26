import PaleyGrowingMatrix

/-! The growing-dimensional descent inequality, in matrix coordinates.
The second term uses the filtration of the smaller kernel. -/
namespace Paley.Growing
open Module Polynomial Finset Matrix
noncomputable section
variable {p s R E L N P M A : ℕ} [Fact p.Prime]
  {σ J : Type*} [Fintype σ] [DecidableEq σ] [Fintype J]

theorem matrix_descent (B : Finset (ZMod p)) (τ : J → Tag σ R E)
    (d : σ) (hs : R ≤ s) (hp : s+N < p) (hb : Fintype.card σ * (2*E-2) ≤ B.card)
    (hi : LinearIndependent (ZMod p) (atom p s ∘ τ))
    (par : Params p B.card (Fintype.card σ) (2*E-2) P M N A L) (hL : 0 < L) :
    (P+1)*nullity (matrix B τ s) ≤ (Fintype.card σ+1)*R*Fintype.card J +
    ((R+L-1)/L)*charge B coords M (smallSpace p s R M E σ) L P (2*E-2) A := by
  let D := matrix B τ s
  let H := (Fintype.card σ+1)*R
  obtain ⟨r,ρ,hl,hz⟩ := row_lower_bound D P H (matrix_degree B τ s)
  let V := LinearMap.ker (Rows.system D P H ρ)
  let w : J → V →ₗ[ZMod p] (ZMod p)[X] := fun j =>
    (LinearMap.proj j).comp ((Rows.unpack p P J).comp V.subtype)
  have hn (x : V) (hx : x ≠ 0) : (fun j => w j x) ≠ 0 := by
    intro he
    apply hx
    apply Subtype.ext
    apply Rows.unpack_injective (I := J) (P := P)
    exact he.trans (map_zero _).symm
  have h := normalized_system (M := M) B τ w d hs hp hb hi hn
    (fun x => Rows.unpack_degree (P := P) (I := J) x.val) hz
  exact hl.trans (Nat.add_le_add_left (h.bound par hL) _)

def basisTags (p s R E : ℕ) [Fact p.Prime] (σ : Type*) [Fintype σ] :=
  Classical.choose (basis_tags p s R E σ)

def mu (B : Finset (ZMod p)) (s R E : ℕ) (σ : Type*) [Fintype σ] [DecidableEq σ] :=
  nullity (matrix B (basisTags p s R E σ) s)

def smallerDim (p s R M E : ℕ) [Fact p.Prime] (σ : Type*) [Fintype σ] [DecidableEq σ] :=
  finrank (ZMod p) (smallSpace p s R M E σ)

def smallerMu (B : Finset (ZMod p)) (s R M E : ℕ) (σ : Type*) [Fintype σ]
    [DecidableEq σ] (j : ℕ) :=
  finrank (Rat p) (below (kernel B coords M (smallSpace p s R M E σ)) (total coords) j)

/-- The first term on the right uses only (k−1)M copies of the smaller
space. Here k = m+1, L denotes the filtration length F, and s denotes s_E.
The coefficient arrays in the smaller space use zero padding. -/
theorem thirteen_sharp (B : Finset (ZMod p)) {m : ℕ} (hdim : 0 < m)
    (hs : R < s) (hp : s+R < p) (hP : P+(2*E-2) < p)
    (hb : m*(2*E-2) < B.card) (hL : 0 < L) (ha : A ≤ 2*E-2)
    (hwidth : L+2*N+m*(2*E-2) ≤ M) (hM : M < R)
    (hroot : (A+1)*(P+A) < (B.card-A)*(N-A)) :
    (P+1)*mu B s R E (Fin m) ≤ (m+1)*R*dimension p s R E (Fin m) +
      ((R+L-1)/L)*(m*M*smallerDim p s R M E (Fin m) +
        B.card * (∑ j ∈ range M, smallerMu B s R M E (Fin m) (j+1)) +
        L*(P+1)*(2*E-2-A)^m) := by
  have h := matrix_descent (P := P) (M := M) (L := L) (N := N) (A := A) B
    (basisTags p s R E (Fin m)) ⟨0,hdim⟩ hs.le (by omega)
    (by rw [Fintype.card_fin]; exact hb.le)
    (Classical.choose_spec (basis_tags p s R E (Fin m))).1
    (by rw [Fintype.card_fin]; exact ⟨hP,ha,by omega,by omega,hroot⟩) hL
  simpa only [charge,Fintype.card_fin,mu,smallerMu,smallerDim,weight] using h

/-- The manuscript factor 2, with integer denominators cleared. -/
theorem thirteen (B : Finset (ZMod p)) {m : ℕ} (hdim : 0 < m)
    (hs : R < s) (hp : s+R < p) (hP : P+(2*E-2) < p)
    (hb : m*(2*E-2) < B.card) (hL : 0 < L) (ha : A ≤ 2*E-2)
    (hwidth : L+2*N+m*(2*E-2) ≤ M) (hM : M < R)
    (hroot : (A+1)*(P+A) < (B.card-A)*(N-A)) :
    (P+1)*mu B s R E (Fin m) ≤ (m+1)*R*dimension p s R E (Fin m) +
      ((R+L-1)/L)*(2*m*M*smallerDim p s R M E (Fin m) +
        B.card * (∑ j ∈ range M, smallerMu B s R M E (Fin m) (j+1)) +
        L*(P+1)*(2*E-2-A)^m) := by
  apply (thirteen_sharp B hdim hs hp hP hb hL ha hwidth hM hroot).trans
  gcongr
  omega
end
end Paley.Growing

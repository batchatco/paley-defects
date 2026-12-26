import PaleySeed

/-! Convert a grid agreement into a nonzero normalized array with room
for J−1 derivatives and e−1 shifts in the second coordinate. -/
namespace Paley.Norm
open Polynomial Finset
variable {p t h e J R k : ℕ} [Fact p.Prime]

noncomputable def start (t h : ℕ) (Z : Fin J → Box p e) : Arr p :=
  ∑ l, ∑ i, ∑ j, Z l i j • seed p t (h-i.val) (h-j.val) l.val

noncomputable def lowerL (p k : ℕ) : Arr p →ₗ[(ZMod p)[X]] Arr p where
  toFun A := lower A k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fact p.Prime] in
theorem lower_start (Z : Fin J → Box p e) (hk : k+e ≤ h+1) :
    lower (start t h Z) k =
    ∑ l, ∑ i, ∑ j, Z l i j • seed p t (h-i.val) (h-j.val-k) l.val := by
  change lowerL p k (start t h Z) = _
  simp only [start,map_sum,map_smul]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact congrArg (fun f : Arr p => Z l i j • f) (lower_seed _ _ _ _ _ _ (by omega))

theorem start_space (Z : Fin J → Box p e) (ht : 0 < t) (htp : t ≤ p)
    (hs : p-t+h < p) (hr : J+2*h ≤ p-t) (hk : k+e ≤ h+1) :
    lower (start t h Z) k ∈ space p (p-t+h) (J+2*h) (2*h) := by
  rw [lower_start Z hk]
  apply Submodule.sum_mem
  intro l _
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact seed_mem ht htp hs (by omega) (by omega) (by omega) (by omega)

omit [Fact p.Prime] in
theorem start_low (Z : Fin J → Box p e) (i j : ℕ) (hj : j+e ≤ h) :
    start t h Z i j = 0 := by
  simp only [start,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_eq_zero fun l _ => sum_eq_zero fun a _ => sum_eq_zero fun d _ => ?_
  rw [seed,ite_eq_right (by omega),mul_zero]

theorem start_grid (Z : Fin J → Box p e) (v : Fin 2 → ZMod p)
    (hr : h+J ≤ R) (hk : k+e ≤ h+1) :
    let U := X+C (v 0)
    let V := X+C (v 1)
    gridL R (v 0) (v 1) (lower (start t h Z) k) =
      (U*V)^(R-h-J) * V^k *
      ∑ l, (∑ i, ∑ j, Z l i j * U^i.val * V^j.val) * weight t J l v := by
  intro U V
  rw [lower_start Z hk,mul_sum]
  simp only [map_sum,map_smul,smul_eq_mul,sum_mul,mul_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [seed_grid (by omega) (by omega) l v,
    show R-(h-i.val)-J = R-h-J+i.val by omega,
    show R-(h-j.val-k)-J = R-h-J+j.val+k by omega]
  unfold U V
  rw [mul_pow,pow_add,pow_add _ _ k,pow_add]
  ring

/-- Factor common to the right hand sides of all the differentiated
grid identities. -/
noncomputable def common (t h R : ℕ) (u v : ZMod p) :=
  ((X+C u)*(X+C v))^(R+t-h)

theorem start_of_agreement {B : Finset (ZMod p)} (agree : Agreement B t e J)
    (hr : h+J ≤ R) (he : e ≤ h+1) :
    ∃ (Q : Box p e) (Z : Fin J → Box p e), start t h Z ≠ 0 ∧
      ∀ k, k+e ≤ h+1 → ∀ v : Fin 2 → ZMod p, (∀ i, v i ∈ B) →
      gridL R (v 0) (v 1) (lower (start t h Z) k) =
        common t h R (v 0) (v 1) * (X+C (v 1))^k * boxValue Q v := by
  obtain ⟨Q,W,⟨v,hv,hn⟩,hag⟩ := agree
  choose Z hz using fun j => translate (W j)
  have hh (k : ℕ) (hk : k+e ≤ h+1) (w : Fin 2 → ZMod p) (hw : ∀ i, w i ∈ B) :
      gridL R (w 0) (w 1) (lower (start t h Z) k) =
        common t h R (w 0) (w 1) * (X+C (w 1))^k * boxValue Q w := by
    have ht := hag w hw
    simp_rw [hz] at ht
    rw [start_grid Z w hr hk]
    rw [← ht,common,show R+t-h = R-h-J+(t+J) by omega,pow_add]
    ring
  refine ⟨Q,Z,?_,hh⟩
  intro h0
  have hh0 := hh 0 (by omega) v hv
  have hzero : lower (start t h Z) 0 = 0 := by rw [h0]; rfl
  rw [hzero,map_zero,pow_zero,mul_one] at hh0
  apply mul_ne_zero _ hn hh0.symm
  exact pow_ne_zero _ (mul_ne_zero (X_add_C_ne_zero _) (X_add_C_ne_zero _))
end Paley.Norm

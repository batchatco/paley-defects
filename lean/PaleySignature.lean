import PaleyFoldFourier
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
open Finset Matrix ZMod
open scoped ComplexConjugate
namespace Paley.Frame
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sign_roots (s : Multiset ℂ) (hs : ∀ z ∈ s, z^2 = 1) :
    ∃ m : ℕ, s.sum = (s.card:ℂ)-2*m ∧ s.prod = (-1:ℂ)^m := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @cons z s ih =>
    obtain ⟨m,hm,hp⟩ := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons,Multiset.prod_cons,Multiset.card_cons,hm,hp]
    rcases sq_eq_one_iff.mp (hs z (by simp)) with h|h
    · exact ⟨m,by rw [h];push_cast;ring, by rw [h,one_mul]⟩
    exact ⟨m+1,by rw [h];push_cast;ring,by rw [h,pow_succ']⟩

theorem involution_trace {r n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hn : n = 2*r+1)
    (ha : A*A = 1) (ht : A.trace^2 = 1)
    (hd : 0 < ((-1:ℂ)^r*A.det).re) : A.trace = 1 := by
  rcases sq_eq_one_iff.mp ht with h|h
  · exact h
  have hh (z) (hz : z ∈ A.charpoly.roots) : z^2 = 1 := by
    have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly A.toLin' z).mpr
      (by rw [charpoly_toLin']; exact Polynomial.isRoot_of_mem_roots hz)
    obtain ⟨v,hv⟩ := he.exists_hasEigenvector
    have h1 := hv.apply_eq_smul
    have h2 : (z^2-1) • v = 0 := by
      rw [sub_smul,one_smul,sq,mul_smul,← h1,← _root_.map_smul,← h1,← LinearMap.comp_apply,
        ← toLin'_mul,ha,toLin'_one,LinearMap.id_apply,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv.2)
  obtain ⟨m,hm,hp⟩ := sign_roots _ hh
  rw [← trace_eq_sum_roots_charpoly,h,
    ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
    charpoly_natDegree_eq_dim,Fintype.card_fin,hn] at hm
  push_cast at hm
  have hmr : m = r+1 := by
    have : (m:ℂ) = r+1 := by linear_combination hm / 2
    exact_mod_cast this
  rw [det_eq_prod_roots_charpoly,hp,hmr,pow_succ,← mul_assoc,← sq,← pow_mul,mul_comm r,
    pow_mul,neg_sq,one_pow,one_pow,one_mul] at hd
  norm_num at hd

end
end Paley.Frame

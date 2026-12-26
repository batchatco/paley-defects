import PaleyFourierSum
open Finset Matrix ZMod
open scoped ComplexConjugate
namespace Paley.Frame
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev HalfIndex (p : ℕ) := Fin (p/2+1)
def point (i : HalfIndex p) : ZMod p := i.val
def wt (i : HalfIndex p) : ℂ := if i.val = 0 then 1/2 else 1
theorem point_val (i : HalfIndex p) : (point i).val = i.val :=
  val_natCast_of_lt (by have := (Fact.out : p.Prime).one_lt;unfold HalfIndex at i;omega)
theorem point_inj : Function.Injective (point (p := p)) :=
  fun i j h => Fin.ext (by rw [← point_val i,← point_val j,h])

theorem fold_sum (hp : p % 4 = 1) (f : ZMod p → ℂ) :
    (∑ j : HalfIndex p, (f (point j)+f (-point j))*wt j) = ∑ x, f x := by
  let S : Finset (ZMod p) := univ.filter fun x => x.val ≤ p/2
  have h1 : ∑ j : HalfIndex p, f (point j) = ∑ x ∈ S, f x := by
    apply sum_bij (fun j _ => point j)
    · intro j _
      simp only [S,mem_filter,mem_univ,true_and,point_val]
      exact Nat.le_of_lt_succ j.isLt
    · exact fun _ _ _ _ h => point_inj h
    · intro x hx
      exact ⟨⟨x.val,Nat.lt_succ_of_le (mem_filter.mp hx).2⟩,mem_univ _,natCast_zmod_val x⟩
    · intros;rfl
  have h2 : (∑ j : HalfIndex p, if j.val = 0 then 0 else f (-point j)) =
      ∑ x ∈ univ \ S, f x := by
    simp_rw [show ∀ j : HalfIndex p, (if j.val = 0 then (0:ℂ) else f (-point j)) = if j.val ≠ 0 then f (-point j) else 0 from fun j => by simp [ne_eq,ite_not]]
    rw [← sum_filter]
    apply sum_bij (fun j _ => -point j)
    · intro j hj
      have hn := (mem_filter.mp hj).2
      have : NeZero (point j) := ⟨fun he => hn (by rw [← point_val j,he,val_zero])⟩
      simp only [mem_sdiff,mem_univ,S,mem_filter,true_and,val_neg_of_ne_zero,point_val]
      have := j.isLt
      omega
    · exact fun _ _ _ _ h => point_inj (neg_injective h)
    · intro x hx
      have hn := (mem_sdiff.mp hx).2
      simp only [S,mem_filter,mem_univ,true_and] at hn
      have : NeZero x := ⟨fun he => hn (by rw [he,val_zero];omega)⟩
      have hl := val_lt x
      refine ⟨⟨(-x).val,by rw [val_neg_of_ne_zero];omega⟩,?_,?_⟩
      · simp only [mem_filter,mem_univ,true_and,val_neg_of_ne_zero];omega
      · change -(↑(-x).val : ZMod p) = x
        rw [natCast_zmod_val,neg_neg]
    · intros;rfl
  have h3 (j : HalfIndex p) : (f (point j)+f (-point j))*wt j =
      f (point j)+(if j.val = 0 then 0 else f (-point j)) := by
    by_cases h : j.val = 0
    · simp [wt,h,point];ring
    simp [wt,h]
  simp_rw [h3]
  rw [sum_add_distrib,h1,h2,add_comm,sum_sdiff (subset_univ _)]

def cosine (a b : ZMod p) := stdAddChar (a*b)+stdAddChar (-(a*b))
def evenDFT (p : ℕ) [Fact p.Prime] : Matrix (HalfIndex p) (HalfIndex p) ℂ :=
  .of fun i j => cosine (point i) (point j)*wt j

theorem even_square (hp : p % 4 = 1) : evenDFT p * evenDFT p = (p:ℂ) • 1 := by
  ext i k
  let f (x : ZMod p) := stdAddChar ((point i+point k)*x)+stdAddChar ((point i-point k)*x)
  have hh (j : HalfIndex p) : evenDFT p i j * evenDFT p j k =
      ((f (point j)+f (-point j))*wt j)*wt k := by
    let x := point i * point j
    let y := point j * point k
    simp only [evenDFT,of_apply,f,cosine,
      show (point i+point k)*point j = x+y by unfold x y;ring,
      show (point i-point k)*point j = x+ -y by unfold x y;ring,
      show (point i+point k)* -point j = -x+ -y by unfold x y;ring,
      show (point i-point k)* -point j = -x+y by unfold x y;ring,AddChar.map_add_eq_mul]
    unfold x y
    ring
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp_rw [hh]
  rw [← sum_mul,fold_sum hp]
  unfold f
  rw [sum_add_distrib,ortho,ortho]
  have hz : point i + point k = 0 ↔ i.val = 0 ∧ k.val = 0 := by
    constructor
    · intro h
      have h1 : i.val+k.val < p := by have := i.isLt; have := k.isLt;omega
      unfold point at h
      rw [← Nat.cast_add] at h
      have h2 := val_natCast_of_lt h1
      rw [h,val_zero] at h2
      omega
    rintro ⟨hi,hk⟩
    simp [point,hi,hk]
  simp only [hz,sub_eq_zero,point_inj.eq_iff,wt]
  by_cases he : i = k
  · subst i
    by_cases h : k.val = 0 <;> simp [h]; ring
  have h : ¬(i.val = 0 ∧ k.val = 0) := fun h => he (Fin.ext (h.1.trans h.2.symm))
  simp only [h,he,ite_false,zero_add,zero_mul,mul_zero]

theorem even_trace (hp : p % 4 = 1) : (evenDFT p).trace = wave (1 : ZMod p) := by
  let f := fun x : ZMod p => (stdAddChar (1*x^2)+stdAddChar (-1*x^2))/2
  have h (i : HalfIndex p) : evenDFT p i i = (f (point i)+f (-point i))*wt i := by
    simp only [evenDFT,of_apply,cosine,f,neg_sq,one_mul,neg_one_mul];rw [sq];ring
  rw [Matrix.trace]
  simp only [diag_apply,h]
  rw [fold_sum hp]
  unfold f
  rw [← sum_div,sum_add_distrib,quadratic_wave hp,quadratic_wave hp,wave_eq hp (-1),leg_minus hp]
  simp

end
end Paley.Frame

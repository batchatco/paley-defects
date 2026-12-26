import PaleyDimension
import PaleyBox

/-! Polynomial coefficient arrays for the enlargement in Section 7. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
abbrev V := Paley.Box.Vec
abbrev Arr (p d : ℕ) [Fact p.Prime] := V d → (ZMod p)[X]
variable {p d R s E h m : ℕ} [Fact p.Prime]

def wt (a : V d) := ∑ i, a i
def cube (d R : ℕ) := Fintype.piFinset (fun _ : Fin d => range R)
def short (R : ℕ) (f : Arr p d) := ∀ a, R ≤ wt a → f a = 0

theorem cube_iff {a : V d} : a ∈ cube d R ↔ ∀ i, a i < R := by
  simp [cube,Fintype.mem_piFinset]

theorem wt_ge (a : V d) (i) : a i ≤ wt a :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem wt_add (a b : V d) : wt (a+b) = wt a + wt b := by simp [wt,sum_add_distrib]

theorem short.inside {f : Arr p d} (hf : short R f) (a : V d) (ha : f a ≠ 0) :
    a ∈ cube d R :=
  cube_iff.mpr fun i => (wt_ge a i).trans_lt (lt_of_not_ge (ha ∘ hf a))

def unitV (i : Fin d) : V d := fun j => if j = i then 1 else 0

theorem wt_unit (i : Fin d) : wt (unitV i) = 1 := by simp [wt,unitV]

def move (b : V d) (f : Arr p d) : Arr p d :=
  fun a => if b ≤ a then f (a-b) else 0

theorem move_add (b a : V d) (f : Arr p d) : move b f (a+b) = f a := by
  rw [move, ite_eq_left (show b ≤ a+b from le_add_self),show a+b-b = a by funext i; simp]

theorem move_short {f : Arr p d} (hf : short R f) {b : V d} {M : ℕ} (hb : R+wt b ≤ M) :
    short M (move b f) := by
  intro a ha
  unfold move
  split
  · rename_i hba
    have := wt_add (a-b) b
    rw [show a-b+b = a by funext i; exact Nat.sub_add_cancel (hba i)] at this
    apply hf
    omega
  rfl

def up (s : ℕ) (i : Fin d) (f : Arr p d) :=
  move (unitV i) (fun a : V d => ((s : (ZMod p)[X]) - (a i : (ZMod p)[X])) * f a)

def op (s : ℕ) (f : Arr p d) : Arr p d :=
  fun a => derivative (f a) + ∑ i, up s i f a

theorem up_at (s : ℕ) (i : Fin d) (f : Arr p d) (a : V d) :
    up s i f a = if 0 < a i then
      ((s : (ZMod p)[X]) - (↑(a i-1 : ℕ))) * f (a-unitV i) else 0 := by
  have he : unitV i ≤ a ↔ 0 < a i := by
    constructor
    · intro hh; have := hh i; simp [unitV] at this; omega
    · intro hh j; unfold unitV; split
      · subst j; exact hh
      · exact Nat.zero_le _
  simp only [up,move,he]; simp [unitV]

theorem op_short {f : Arr p d} (hf : short R f) : short (R+1) (op s f) := by
  intro a ha
  rw [op,hf a (by omega),map_zero,zero_add]
  refine sum_eq_zero fun i _ => ?_
  unfold up
  apply move_short (R := R) _ (by rw [wt_unit]) a ha
  intro x hx
  simp only [hf x hx,mul_zero]

def test (R : ℕ) (v : Fin d → ZMod p) (f : Arr p d) :=
  ∑ a ∈ cube d R, f a * denom v R a

def vanishes (B : Finset (ZMod p)) (R : ℕ) (f : Arr p d) :=
  ∀ v : Fin d → ZMod p, (∀ i, v i ∈ B) → test R v f = 0

end
end Paley.Raise

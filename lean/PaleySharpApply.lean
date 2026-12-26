import PaleySharpSizes

/-! Apply the uniform theorem after trimming to the selected real threshold. -/
namespace Paley.Raise
open Polynomial Finset Growing
noncomputable section
variable {p d t e J n k : ℕ}
variable {s E R K D q M L : ℕ}
variable {H j h l : ℕ}
variable {P N A u : ℕ} {δ θ w z v τ a g : ℝ}
open Real
variable {i I : ℕ}
open Filter
variable {b c C U Y : ℝ}
variable {γ : ℝ}

theorem scale_defect (hg : 1/3 ≤ γ) (hu : γ < 1/2) (hb : 0 ≤ b)
    (hc : critical (1-2*γ) < C) (hs : 1/3 < γ ∨ C ≤ 3*b)
    (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ (A B : Finset (ZMod p)) (G : Subgroup (ZMod p)ˣ) (u : ZMod p → (ZMod p)ˣ),
      p ≤ 2*k*Nat.card G → 2*Nat.card G ≤ p →
      (p:ℝ)^γ*exp (b*logRoot p) ≤ A.card → (p:ℝ)^γ*exp (b*logRoot p) ≤ B.card →
      (A.card:ℝ)*B.card*exp (-(C*logRoot p)) ≤ (defect A B G u:ℝ) := by
  have h0 : 0 < 1-2*γ := by linarith
  obtain ⟨hC,hcrit⟩ := above_critical h0 hc
  obtain ⟨x,hx⟩ := eventually_atTop.mp ((size_conditions (C := C) hg hu hb hs hk).and
    (trim_defect h0 hC hcrit))
  obtain ⟨N,hN⟩ := root_eventually x
  refine ⟨N,?_⟩
  intro p hp hn A B G u hi ht ha hB
  obtain ⟨hs',hd⟩ := hx (logRoot p) (hN p hn hp.out.one_lt)
  have h1 := hp.out.pos
  have h2 := (root_eq hp.out.one_lt).2
  have h3 : exp (logRoot p ^ 3) = p := by rw [h2,exp_log (by positivity)]
  obtain ⟨h4,h5,h6,h7,h8⟩ := hs' p (Nat.card G) h3 hi ht
  have hh : exp (γ*logRoot p^3+b*logRoot p) = (p:ℝ)^γ*exp (b*logRoot p) := by
    rw [h2,exp_add,mul_comm γ,rpow_def_of_pos (by positivity)]
  exact hd p (trimSize γ b (logRoot p)) A B G u (Nat.ceil_le.mpr (hh.trans_le ha))
    (Nat.ceil_le.mpr (hh.trans_le hB)) h4 h5 ht h6 h7 h8

end
end Paley.Raise

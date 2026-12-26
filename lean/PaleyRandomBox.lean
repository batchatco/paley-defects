import PaleyRandom
open Real Finset
open scoped Classical
namespace Paley.Barrier
noncomputable section
variable {N h n m d J p : ℕ} {μ δ γ η : ℝ}

abbrev Pick (N h : ℕ) := Σ S : ↥((univ : Finset (Fin N)).powersetCard h), (↥S.val → Bool)

def switches (w : Pick N h) (i : Fin N) :=
  if hi : i ∈ w.1.val then w.2 ⟨i,hi⟩ else false

theorem pick_card (N h : ℕ) : Fintype.card (Pick N h) ≤ (2*N)^h := by
  rw [Fintype.card_sigma]
  apply le_trans (sum_le_card_nsmul _ _ (2^h) ?_)
  · rw [card_univ,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin,
        smul_eq_mul,mul_comm,mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
  intro s _
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,(mem_powersetCard.mp s.property).2]

def Good (μ δ : ℝ) (a : Fin N → Fin N → Bool) (h : ℕ) :=
  ∀ (A B : Finset (Fin N)), h ≤ A.card → h ≤ B.card →
    ∀ u v : Fin N → Bool, (∑ i ∈ A, ∑ j ∈ B, sign (u i)*sign (v j)*(sign (a i j)-μ))
      ≤ δ*A.card*B.card

theorem extend_box (a : Fin N → Fin N → Bool) (hp : 0 < h)
    (hw : ∀ A B : Finset (Fin N), A.card = h → B.card = h →
      ∀ u v : Fin N → Bool, (∑ i ∈ A, ∑ j ∈ B, sign (u i)*sign (v j)*(sign (a i j)-μ))
        ≤ δ*(h*h:ℕ)) : Good μ δ a h := by
  intro A B ha hb u v
  let f := fun i j => sign (u i)*sign (v j)*(sign (a i j)-μ)
  have x (S : Finset (Fin N)) (hs : S.card = h) :
      (-(δ*h))*B.card ≤ ∑ j ∈ B, -(∑ i ∈ S, f i j) := by
    apply Raise.extend_column _ hp _ B hb
    intro T ht
    rw [sum_neg_distrib,sum_comm,ht]
    have hh := hw S T hs ht u v
    rw [Nat.cast_mul] at hh
    unfold f
    linarith only [hh]
  have y : (-(δ*B.card))*A.card ≤ ∑ i ∈ A, -(∑ j ∈ B, f i j) := by
    apply Raise.extend_column _ hp _ A ha
    intro S hs
    have hx := x S hs
    rw [sum_neg_distrib,sum_comm] at hx
    rw [sum_neg_distrib,hs]
    linarith only [hx]
  rw [sum_neg_distrib] at y
  unfold f at y
  linarith only [y]

theorem random_box (hl : 0 ≤ μ) (hu : μ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hp : 0 < h) (hn : 0 < N) (hc : 32*log (2*N) < h*δ^2) :
    ∃ a : Fin N → Fin N → Bool, Good μ δ a h := by
  let S := fun w : Pick N h × Pick N h => w.1.1.val ×ˢ w.2.1.val
  let s := fun (w : Pick N h × Pick N h) (i : Fin N × Fin N) =>
    sign (switches w.1 i.1)*sign (switches w.2 i.2)
  have h1 (w i) : |s w i| = 1 := by simp [s,abs_mul,sign_abs]
  have h2 (w) : (S w).card = h*h := by
    rw [show S w = _ from rfl,card_product,(mem_powersetCard.mp w.1.1.property).2,
      (mem_powersetCard.mp w.2.1.property).2]
  have h3 : (Fintype.card (Pick N h × Pick N h):ℝ) < exp ((↑(h*h:ℕ):ℝ)*(δ^2/16)) := by
    rw [Fintype.card_prod]
    apply lt_of_le_of_lt (Nat.cast_le.mpr (Nat.mul_le_mul (pick_card N h) (pick_card N h)))
    push_cast
    rw [← log_lt_iff_lt_exp (by positivity),log_mul (by positivity) (by positivity),log_pow]
    linarith only [mul_lt_mul_of_pos_left hc (by positivity : (0:ℝ)<h)]
  obtain ⟨a,ha⟩ := simultaneous hl hu hd hd' S s h1 h2 h3
  refine ⟨fun i j => a (i,j),extend_box _ hp ?_⟩
  intro A B hA hB u v
  let x : Pick N h := ⟨⟨A,mem_powersetCard.mpr ⟨subset_univ _,hA⟩⟩,fun i => u i.val⟩
  let y : Pick N h := ⟨⟨B,mem_powersetCard.mpr ⟨subset_univ _,hB⟩⟩,fun i => v i.val⟩
  have hh := ha (x,y)
  unfold deviation S at hh
  rw [sum_product] at hh
  refine le_trans (le_of_eq ?_) hh.le
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp [s,switches,x,y,hi,hj]

end
end Paley.Barrier

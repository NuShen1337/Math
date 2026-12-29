import Theoretical.Inverse.SignRepair.CorrectSystem

/-! # Accumulating the quadratic errors across finitely many generators -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

variable {σ : V → V → Bool} {X : Table V d}

theorem repair_subset [NeZero d] (hs : ∀ i j, σ i j = σ j i) (hd : ∀ i, σ i i = false)
    (h : Approx σ δ X) (hz : 0 ≤ δ) (ht : 2*δ ≤ 1) (S : Finset V)
    (he : 8*S.card*δ ≤ 1) :
    ∃ Y : Table V d, Approx σ (δ+8*S.card*δ^2) Y ∧
      (∀ i ∈ S, FixedAt σ Y i) ∧ ∀ i, ‖X i-Y i‖ ≤ 2*S.card*δ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨X,by simpa using h,by simp,by simp⟩
  | @insert k S hn ih =>
    rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one] at he ⊢
    have hs' : 8*S.card*δ ≤ 1 := by linarith
    obtain ⟨Y,hY,hi,hm⟩ := ih hs'
    let e := δ + 8*S.card*δ^2
    have hl : e ≤ 2*δ := by
      unfold e
      linarith [mul_le_mul_of_nonneg_right hs' hz]
    have hp : 0 ≤ e := by unfold e; positivity
    obtain ⟨Z,hZ,hk,hf,hg⟩ := pivot hs hd hY (hl.trans ht) k
    refine ⟨Z,⟨hZ.signs,?_⟩,?_,?_⟩
    · intro i j
      refine (hZ.bound i j).trans ?_
      have hh := mul_self_le_mul_self hp hl
      unfold e at hh
      linarith
    · intro i hmem
      rcases mem_insert.mp hmem with rfl|h'
      · exact hk
      · exact hf i (hi i h')
    · intro i
      refine (norm_sub_le_norm_sub_add_norm_sub (X i) (Y i) (Z i)).trans ?_
      have hh := (hg i).trans hl
      linarith [hm i]

end BoundaryDomains.Pauli

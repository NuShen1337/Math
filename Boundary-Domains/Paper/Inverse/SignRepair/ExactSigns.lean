import Theoretical.Inverse.SignRepair.SignInduction

/-! # Signed generator relations at the original complex order -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

theorem exact_signs [Fintype V] [NeZero d] {σ : V → V → Bool} {X : Table V d}
    (hs : ∀ i j, σ i j = σ j i) (hd : ∀ i, σ i i = false)
    (h : Approx σ δ X) (hz : 0 ≤ δ) (ht : 2*δ ≤ 1) (he : 8*Fintype.card V*δ ≤ 1) :
    ∃ Y : Table V d, (∀ i, Symmetry 1 (Y i)) ∧ (∀ i, FixedAt σ Y i) ∧
      ∀ i, ‖X i-Y i‖ ≤ 2*Fintype.card V*δ := by
  obtain ⟨Y,hY,hf,hy⟩ := repair_subset hs hd h hz ht univ (by rwa [card_univ])
  exact ⟨Y,hY.signs,fun i => hf i (mem_univ i),by rwa [card_univ] at hy⟩

end BoundaryDomains.Pauli

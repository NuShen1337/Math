import Theoretical.Bounds.WorstCase.TestCost
import Theoretical.Bounds.Weights.GramLower

/-! # Separate edge realizations and the minimum for an edgeless input -/

noncomputable section
namespace BoundaryDomains.Bounds.Sparse

open Matrix Worst Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {K V : Type} [RCLike K] {s Δ d r k : ℕ} {z : ℝ}

theorem edge_by_edge (K : Type) [RCLike K] (r : ℕ) :
    ∀ H : Block K r r, H = 0 ∨ H = 1 →
      ∃ X Y : Block K (2*r) r, Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧ Xᴴ * Y = H := by
  rintro H (rfl|rfl)
  · refine ⟨standardFrame K r (0:Fin 2),standardFrame K r (1:Fin 2),?_⟩
    simp [standardFrame_cross]
  · refine ⟨standardFrame K r (0:Fin 2),standardFrame K r (0:Fin 2),?_⟩
    simp [standardFrame_cross]

theorem edgeless [Nonempty V] (G : Test V s Δ) (hg : ∀ i, G.adj i = ∅)
    (X : Frames K d (fun _ : V => r)) (hx : Ortho X) (hz : 0 ≤ z) : gramCost G X z = r := by
  apply le_antisymm
  · let Y : Frames K r (fun _ : V => r) := fun _ => 1
    have hy : GramFits G X Y z := by
      refine ⟨fun _ => ?_,?_⟩
      · simp [Y]
      · intro i j h
        rw [hg] at h
        exact (notMem_empty _ h).elim
    exact hy.cost
  · obtain ⟨Y,hY⟩ := gram_attained G hx hz
    obtain ⟨i⟩ := ‹Nonempty V›
    have h := (rank_mul_le_right (Y i)ᴴ (Y i)).trans (Y i).rank_le_card_height
    rw [hY.1 i,rank_one,Fintype.card_fin,Fintype.card_fin] at h
    exact h

end BoundaryDomains.Bounds.Sparse

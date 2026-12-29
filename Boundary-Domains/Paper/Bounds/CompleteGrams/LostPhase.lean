import Theoretical.Bounds.CompleteGrams.MatrixRanges

/-! # A change of sign preserves the range but changes the prescribed block -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

theorem phase_flip {X : Block K d m} (hx : Xᴴ * X = 1) (hm : 0 < m) :
    (-X)ᴴ * (-X) = 1 ∧ (-X) * (-X)ᴴ = X * Xᴴ ∧
    Xᴴ * (-X) = -1 ∧ Xᴴ * (-X) ≠ Xᴴ * X := by
  simp only [conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,hx,true_and]
  intro h
  have hq := congrFun (congrFun h ⟨0,hm⟩) ⟨0,hm⟩
  norm_num at hq

theorem lost_phase (K : Type) [RCLike K] (m : ℕ) (hm : 0 < m) :
    ∃ X Y : Block K m m, Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧ X * Xᴴ = Y * Yᴴ ∧
      Xᴴ * Y ≠ Xᴴ * X ∧ ‖Xᴴ * Y‖ = ‖Xᴴ * X‖ := by
  have hx : (1 : Block K m m)ᴴ * 1 = 1 := by simp
  obtain ⟨hy,he,hneg,hne⟩ := phase_flip hx hm
  exact ⟨1,-1,hx,hy,he.symm,hne,by rw [hneg,hx,norm_neg]⟩

end BoundaryDomains.Bounds

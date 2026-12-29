import Statement.Inverse.EdgePhases.EdgeScale
import Theoretical.Inverse.Axes.Retained

/-! # Two isometries preserve the operator norm of the cross term -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m : ℕ} {A B : Block ℂ d m}

theorem edge_overlap (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1) :
    ‖plane B * plane A‖ = ‖Bᴴ * A‖ := by
  apply le_antisymm
  · have he : plane B * plane A = B * (Bᴴ*A) * Aᴴ := by
      simp only [plane, Matrix.mul_assoc]
    rw [he]
    exact two_isometries hb ha
  · have he : Bᴴ * (plane B * plane A) * A = Bᴴ*A := by
      unfold plane
      simp only [← Matrix.mul_assoc]
      rw [hb,Matrix.one_mul,Matrix.mul_assoc _ Aᴴ A,ha,Matrix.mul_one]
    have h := frame_contraction hb
    rw [← he]
    exact (l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (frame_contraction ha)).trans
        ((l2_opNorm_mul _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (by rwa [l2_opNorm_conjTranspose]))))

end BoundaryDomains.Phase

import Theoretical.Inverse.RankIdeal.BlockArithmetic
import Theoretical.Inverse.RankIdeal.LiftMatrix

/-! # Rank cannot increase under multiplication in the quotient -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable {D : Tower} [Fintype I] [Fintype J] [Fintype K]

theorem rk_mul_left (A : Matrix I J D.Space) (B : Matrix J K D.Space) :
    D.rk (A*B) ≤ D.rk A := by
  obtain ⟨X,rfl⟩ := lift_matrix D A
  obtain ⟨Y,rfl⟩ := lift_matrix D B
  rw [← Matrix.map_mul]
  apply le_of_tendsto_of_tendsto' (rk_limit (X*Y)) (rk_limit X)
  intro i
  unfold count
  rw [panel_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (rank_mul_le_left _ _)) (by positivity)

theorem rk_mul_right (A : Matrix I J D.Space) (B : Matrix J K D.Space) :
    D.rk (A*B) ≤ D.rk B := by
  obtain ⟨X,rfl⟩ := lift_matrix D A
  obtain ⟨Y,rfl⟩ := lift_matrix D B
  rw [← Matrix.map_mul]
  apply le_of_tendsto_of_tendsto' (rk_limit (X*Y)) (rk_limit Y)
  intro i
  unfold count
  rw [panel_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (rank_mul_le_right _ _)) (by positivity)

end BoundaryDomains.RankRing

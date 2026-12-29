import Theoretical.Inverse.RankIdeal.BlockArithmetic
import Theoretical.Inverse.RankIdeal.LiftMatrix

/-! # The two support ranks agree with rectangular rank -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable {D : Tower} [Fintype I] [Fintype J]

theorem rk_gram (A : Matrix I J D.Space) : D.rk (Aᴴ*A) = D.rk A := by
  obtain ⟨X,rfl⟩ := lift_matrix D A
  rw [← reduce_matrix_star,← Matrix.map_mul]
  apply tendsto_nhds_unique (rk_limit (Xᴴ*X))
  apply (rk_limit X).congr
  intro i
  rw [count,count,panel_mul,panel_star,rank_conjTranspose_mul_self]

theorem rk_range (A : Matrix I J D.Space) : D.rk (A*Aᴴ) = D.rk A := by
  obtain ⟨X,rfl⟩ := lift_matrix D A
  rw [← reduce_matrix_star,← Matrix.map_mul]
  apply tendsto_nhds_unique (rk_limit (X*Xᴴ))
  apply (rk_limit X).congr
  intro i
  rw [count,count,panel_mul,panel_star,rank_self_mul_conjTranspose]

end BoundaryDomains.RankRing

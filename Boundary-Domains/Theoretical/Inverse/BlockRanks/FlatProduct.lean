import Statement.Inverse.BlockRanks.BlockData

/-! # Flattening respects block arithmetic -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem flat_mul [Fintype J] (A : Grid I J d) (B : Grid J K d) :
    flat (A * B) = flat A * flat B := by
  ext i k
  simp only [flat,Matrix.comp_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

theorem flat_sub (A B : Grid I J d) : flat (A-B) = flat A - flat B := by
  rfl

theorem flat_star (A : Grid I J d) : flat Aᴴ = (flat A)ᴴ := by
  rfl

theorem flat_one [DecidableEq I] : flat (1 : Grid I I d) = 1 := by
  exact Matrix.comp_one

end BoundaryDomains.RankRing

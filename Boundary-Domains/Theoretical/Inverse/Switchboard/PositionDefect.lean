import Statement.Inverse.Neutral.Switchboard
import Theoretical.Inverse.Matchings.MatchScalar

/-! # One rational unitary realizes all prescribed site values -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem position_defect (F : Coeff) (v : Fin n → ℚ)
    (h : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    ∃ U : Square (8*n), U ∈ unitary (Square (8*n)) ∧
      (∀ i j, F.admits (U i j)) ∧ defect U = display v := by
  choose A hA _ he using fun i => rational_scalar_block (h i).1 (h i).2
  have hu : (blockDiagonal A)ᵀ * blockDiagonal A = 1 := by
    rw [blockDiagonal_transpose,← blockDiagonal_mul]
    simp only [hA]
    exact blockDiagonal_one
  refine ⟨_,sites_unitary hu,sites_coeff _ _,?_⟩
  let M : Fin n → LocalBlock := fun i => (A i)ᵀ
  have hc : (1/4:ℚ) • ((2:ℚ) • (1 : Fin n → LocalBlock) - A - M) =
      fun i => v i • (1 : LocalBlock) := by
    funext i
    exact he i
  have hh := congrArg blockDiagonal hc
  rw [blockDiagonal_smul,blockDiagonal_sub,blockDiagonal_sub,blockDiagonal_smul,
    blockDiagonal_one,show blockDiagonal M = (blockDiagonal A)ᵀ from
      (blockDiagonal_transpose A).symm] at hh
  have hk := congrArg (sitesMap n) hh
  rw [sites_scalar,map_sub,map_sub,sites_scalar,map_one,sites_adjoint] at hk
  simpa [defect,display,scalarSites] using hk

end BoundaryDomains.Clock

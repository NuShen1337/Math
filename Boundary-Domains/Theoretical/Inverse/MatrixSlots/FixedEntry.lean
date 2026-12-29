import Statement.Inverse.Obstruction.GateList
import Theoretical.Foundations.Corners.ResidualAlgebra

/-! # Recovering the original projection from its reflection -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem sign_reflect (P : Square d) : meanSign (Residual.reflect P) = P := by
  rw [meanSign,Residual.reflect,add_sub_cancel,← two_smul ℂ P,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem self_reflect {P : Square d} (hp : IsProjection P) :
    (Residual.reflect P)ᴴ = Residual.reflect P := by
  rw [Residual.reflect,conjTranspose_sub,conjTranspose_add,hp.hermitian,conjTranspose_one]

end BoundaryDomains.RankRing

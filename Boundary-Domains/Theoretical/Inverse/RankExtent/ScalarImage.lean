import Theoretical.Inverse.Transfer.EvaluateRank

/-! # The scalar copy of the ground field in a rank quotient -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] {D : Tower}

theorem scalars_preserve_star (D : Tower) : PreservesStar (scalars D) := by
  intro x
  rw [scalars,RingHom.comp_apply,RingHom.comp_apply,reduce_star]
  congr 1
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,star_smul,star_one]

end BoundaryDomains.RankRing

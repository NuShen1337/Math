import Theoretical.Inverse.Shortening.ShortPrice
import Paper.Inverse.Programs.RankModels

/-! # Equality of complex model classes after shortening -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

variable [Fintype J] (L : J → Expr V)

theorem strict_best : best .complex (shorten L) 0 = best .complex L 0 := by
  apply le_antisymm
  · refine le_best fun d hd => ?_
    rw [← strict_price L d]
    exact best_le _ _ _ hd
  · refine le_best fun d hd => ?_
    rw [strict_price L d]
    exact best_le _ _ _ hd

theorem same_rank :
    Nonempty (RankModel .complex (shorten L)) ↔ Nonempty (RankModel .complex L) := by
  rw [← strict_iff_rank,← strict_iff_rank,strict_best]

end BoundaryDomains.Short

import Theoretical.Inverse.EdgePhases.ProjectionOverlap
import Paper.Inverse.Paths.EquationColumns

/-! # Exact transfer of a row residual to one graph edge -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {F : Coeff} {d m : ℕ} {Z : Axes d m}
variable {X : BoundaryDomains.Table V m}

theorem calibrated_edge (p : Row V) (h : Orthogonal Z) (hx : Feasible F X) :
    ‖plane (p.signCol Z) * plane (p.trailCol Z X)‖ =
      ‖p.value X‖ / Real.sqrt (calibration p) := by
  obtain ⟨ha,hb,he⟩ := p.columns h hx
  rw [edge_overlap ha hb,he,norm_smul,norm_mul,norm_inv,norm_inv,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _),← mul_inv,← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Nat.cast_mul,div_eq_mul_inv,mul_comm]
  rfl

end BoundaryDomains.Phase

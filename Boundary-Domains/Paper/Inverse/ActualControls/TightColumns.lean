import Paper.Inverse.Paths.EquationColumns
import Theoretical.Inverse.ActualControls.ScaledResidual

/-! # An exact spectral loss with the sharper scaled edge bound -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Program Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m : ℕ} {V W J : Type} {F : Coeff} {z : ℝ}

theorem Row.scaled_vertex (p : Row V) {X : Table V m} {Z : Axes d m}
    (h : Orthogonal Z) (hx : Feasible F X) (hz : 0 ≤ z) :
    ∃ P : Square d, IsProjection P ∧ plane (p.trailCol Z X) * P = P ∧
      ‖plane (p.signCol Z) * P‖ ≤ z / Real.sqrt ((p.ends.card:ℝ)*p.path.card) ∧
      P.rank + badCount (p.value X) z = m := by
  have hh := normalized_edge (p.trail_iso h hx) (p.sign_iso h) (p.inner X h) hz
  rw [norm_mul,norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _),← mul_inv,← Real.sqrt_mul (by positivity),mul_comm _ z]
    at hh
  simpa only [div_eq_mul_inv] using hh

end BoundaryDomains.Compiler

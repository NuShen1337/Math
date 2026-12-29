import Theoretical.Inverse.Calibration.Compression
import Theoretical.Inverse.Calibration.TwoPorts

/-! # The choice of unitary precedes all local comparisons -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

theorem read_ports (W : Panels d) (Z : Axes d m) (i j : Axis) (hz : Orthogonal Z) :
    ∃ U : Forms.Frame m, ∀ a : Allowance, Related a W →
      Near a 102680 (spaces Z i) (firstAxis W false) →
      Near a 102680 (spaces Z j) (firstAxis W true) →
      ∀ s, Near a 1200000 (selected W s) (axisGraph Z i j U.val s) := by
  obtain ⟨U,hu⟩ := local_polar ((Z j)ᴴ * middle W * Z i)
  refine ⟨U,fun a h hp hq => ?_⟩
  have he := hu a _ (h.compressed hz hp hq)
  exact h.output_pair hp hq (h.axes_unitary hz hp hq (U := U) he)

end BoundaryDomains.Compiler

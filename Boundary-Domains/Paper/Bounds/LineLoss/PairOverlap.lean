import Theoretical.Bounds.LineLoss.TwoFrames
import Paper.Bounds.Spectra.FrameInput

/-! # The edge norm and trace of the moving pair -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Matrix Finset Plateau
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
variable {x t : ℝ}

theorem line_norm (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖linePair x false * linePair x true‖ = x := by
  rw [linePair,linePair,← Spectral.cross_control first_unit (moving_unit hx),
    axis_cross,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]

theorem line_trace (x : ℝ) :
    (linePair x false * linePair x true).trace.re = x^2 := by
  rw [linePair,linePair,← Matrix.mul_assoc,Matrix.mul_assoc firstAxis,axis_cross,
    trace_mul_comm,← Matrix.mul_assoc]
  have hj := congrArg conjTranspose (axis_cross x)
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at hj
  rw [hj]
  simp [sq]

theorem line_zero : linePair 0 false * linePair 0 true = 0 :=
  norm_eq_zero.mp (line_norm ⟨le_rfl,zero_le_one⟩)

end BoundaryDomains.Bounds.Loss

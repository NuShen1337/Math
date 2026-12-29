import Theoretical.Inverse.MatrixDimension.MatrixModel
import Theoretical.Inverse.Programs.TraceThreshold
import Statement.Inverse.Pullback.EnergyData
import Statement.Inverse.ClockProgram.NewLocalData

/-! # The trace metric and rational expression evaluation on square matrices -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem matrix_metric (ht : D.tr = matrixTr d) : Metric D := by
  constructor
  · intro B
    rw [energy,ht]
    exact hs_nonneg B
  · intro B
    rw [ht]
    change (Bᴴ.trace).re/d = B.trace.re/d
    rw [trace_conjTranspose,Complex.star_def,Complex.conj_re]
  · intro s B
    rw [ht]
    change ((s:ℂ) • B).trace.re/d = s*(B.trace.re/d)
    rw [trace_smul,smul_eq_mul,Complex.re_ofReal_mul,mul_div_assoc]
  · intro s B
    rw [star_smul,Complex.star_def,Complex.conj_ofReal]

theorem matrix_value (f : Table V d) (e : Expr V) : value f e = eval f e := by
  induction e with
  | var i => rfl
  | const q => exact Algebra.algebraMap_eq_smul_one (q:ℂ)
  | add e g he hg => exact congrArg₂ (·+·) he hg
  | mul e g he hg => exact congrArg₂ (·*·) he hg
  | adj e he => exact congrArg star he

end BoundaryDomains.Controller

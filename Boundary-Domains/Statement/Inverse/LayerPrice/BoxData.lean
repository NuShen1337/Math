import Statement.Inverse.ClockProgram.NewLocalData
import Statement.Foundations.Coefficients.EntriesData

/-! # Coefficient restrictions and the unit ball -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

structure InBox (F : Coeff) (A : Square d) : Prop where
  field : Entries F A
  small : ‖A‖ ≤ 1

end BoundaryDomains.Controller

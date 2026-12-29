import Statement.Foundations.Saturation.ArenaStrategy

/-! # The synchronous tracial value in arbitrary positive matrix orders -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

def Arena.syncValue (G : Arena m n) : ℝ :=
  sSup {p : ℝ | ∃ d, 0 < d ∧ ∃ M : Strategy m n d, Measurement M ∧ p = 1-G.loss M}

end BoundaryDomains.Saturation

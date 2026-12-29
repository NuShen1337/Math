import Statement.Inverse.Programs.ProgramData

/-! # Counting rank losses in an oriented compression -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ : Type} {d : ℕ}

def signDefect (j : ι) (X : Table ι d) : ℕ := (X j * X j + 1).rank

def crossingDefect (j : ι) (X : Table ι d) (i : ι) : ℕ :=
  (X j * X i - X i * X j).rank

def cornerCost (j : ι) (X : Table ι d) (i : ι) : ℕ :=
  2 * (crossingDefect j X i + 2 * signDefect j X)

def occurrences (b : ι → ℕ) : Expr ι → ℕ
  | .var i => b i
  | .const _ => 0
  | .add u v => occurrences b u + occurrences b v
  | .mul u v => occurrences b u + occurrences b v
  | .adj u => occurrences b u

def conjugateMatrix (M : Square d) : Square d := (Mᴴ)ᵀ

end BoundaryDomains.Moment

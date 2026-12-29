import Statement.Bounds.Volume.MetricPath
import Statement.Foundations.Experiments.Definitions

/-! # Successive volumes of an ordered orthonormal basis -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d m n : ℕ} {M N Z : Square d}

/-- Prefix of the fixed terminal eigenbasis. -/
def prefixFrame (U : Square d) (hn : n ≤ d) : Block ℂ d n :=
  U.submatrix id (Fin.castLE hn)

/-- Projection onto a prefix transported by the inverse path. -/
def prefixRange (Y U : Square d) (hn : n ≤ d) : Square d :=
  columnProjection (Y * prefixFrame U hn)

def prefixLog (Y U : Square d) (hn : n ≤ d) : ℝ :=
  -volume ((Y * prefixFrame U hn)ᴴ * (Y * prefixFrame U hn))

/-- Orthogonal increment contributed by one more column. -/
def flagSlice (Y U : Square d) (i : Fin d) : Square d :=
  prefixRange Y U i.isLt - prefixRange Y U i.isLt.le

def flagGain (Y U : Square d) (i : Fin d) : ℝ :=
  prefixLog Y U i.isLt - prefixLog Y U i.isLt.le

end BoundaryDomains.Bounds.Flow

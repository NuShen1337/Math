import Statement.Inverse.Dimension.RankData

/-! # Normalized real trace of a complex matrix -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

def matrixTr (d : ℕ) : Square d →+ ℝ where
  toFun X := X.trace.re/d
  map_zero' := by simp
  map_add' := by intro A B; simp [add_div]

end BoundaryDomains.Free

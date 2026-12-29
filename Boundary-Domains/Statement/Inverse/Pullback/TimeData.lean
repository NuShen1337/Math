import Statement.Inverse.Pullback.SplitData

/-! # Registers at a finite time in the original algebra -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

def scan (W : Split R) (t : ℕ) (X : R) := (pull W.tail)^[t] X

def readAt (W : Split R) (t : ℕ) (X : R) := pull W.head (scan W t X)

def growth (t : ℕ) : ℝ := 8^t

end BoundaryDomains.Controller

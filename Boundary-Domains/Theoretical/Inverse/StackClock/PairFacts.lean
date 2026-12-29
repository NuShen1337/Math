import Theoretical.Inverse.StackClock.Quadrant

/-! # Direct sum identities shared by all layers -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem pair_minus : diagonalPair (A,B)-diagonalPair (C,E) = diagonalPair (A-C,B-E) :=
  (map_sub diagonalPair (A,B) (C,E)).symm

theorem pair_times : diagonalPair (A,B)*diagonalPair (C,E) = diagonalPair (A*C,B*E) :=
  (map_mul diagonalPair (A,B) (C,E)).symm

theorem pair_star : star (diagonalPair (A,B)) = diagonalPair (star A,star B) :=
  (map_star diagonalPair (A,B)).symm

theorem pair_smul (x : ℂ) : x • diagonalPair (A,B) = diagonalPair (x • A,x • B) :=
  (map_smul diagonalPair x (A,B)).symm

end BoundaryDomains.Controller

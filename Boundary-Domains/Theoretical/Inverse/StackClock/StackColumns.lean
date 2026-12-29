import Theoretical.Inverse.StackClock.PairFacts

/-! # Exact head and tail formulas on a block diagonal operator -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable (W : Split (Square d)) (p : ℚ)

theorem top_pull (X Y : Square d) :
    pull (attach W p).head (diagonalPair (X,Y)) = diagonalPair (X,X) := by
  simp only [pull,attach,Bool.false_eq_true,↓reduceIte,quad_star,quad_pair,quad_product,qadd,
    conjTranspose_one,conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,
    Matrix.mul_one,zero_add,add_zero]

theorem bottom_pull (X Y : Square d) :
    pull (attach W p).tail (diagonalPair (X,Y)) =
    quad (pull W.head Y) (mixed W.head W.tail Y) (mixed W.tail W.head Y) (pull W.tail Y) := by
  simp only [pull,mixed,attach,quad_star,quad_pair,quad_product,qadd,conjTranspose_zero,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
  rfl

theorem top_cross (X Y : Square d) :
    mixed (attach W p).head (attach W p).tail (diagonalPair (X,Y)) = 0 := by
  simp only [mixed,attach,Bool.false_eq_true,↓reduceIte,quad_star,quad_pair,quad_product,
    conjTranspose_one,conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,
    add_zero,qzero]

theorem bottom_cross (X Y : Square d) :
    mixed (attach W p).tail (attach W p).head (diagonalPair (X,Y)) = 0 := by
  simp only [mixed,attach,Bool.false_eq_true,↓reduceIte,quad_star,quad_pair,quad_product,
    conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.mul_one,zero_add,add_zero,qzero]

end BoundaryDomains.Controller

import Theoretical.Foundations.FiniteTestCost.VectorGate
import Statement.Foundations.FiniteTestCost.Counts
import Theoretical.Foundations.FiniteTestCost.MatrixNorms

/-! # Costs of entrywise operations on an integral matrix -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r u v : ℝ} {M N : IntBlock d} {a b c : ℕ} {x y : GaussianInt}

theorem arrange_bound {f : Fin d → Fin d → Trace GaussianInt}
    (h : ∀ i j, Budget (f i j) a u) :
    Budget (arrange f) (d*(d*a)) u :=
  (wires_bound fun i => wires_bound (h i)).view _

theorem same_bound (M N : IntBlock d) (u : ℝ) : Budget (sameMatrix M N) (equalityCount d) u :=
  verify_bound fun _ _ => bit_bound _ _

theorem transpose_bound (h : Small M u) : Budget (transposeStar M) (matrixCount d) u :=
  arrange_bound (fun i j => store_bound (h.adjoint i j))

theorem subtract_bound (hm : Small M u) (hn : Small N u) :
    Budget (difference M N) (matrixCount d) (2*u) :=
  arrange_bound fun i j => store_bound (two_sub_size (hm i j) (hn i j))

theorem scale_bound (hx : ‖(x:ℂ)‖ ≤ v) (hm : Small M u) :
    Budget (scaleBy x M) (matrixCount d) (v*u) :=
  arrange_bound fun i j => store_bound (two_mul_size hx (hm i j))

theorem trace_bound (hu : 0 ≤ u) (hm : Small M u) :
    Budget (diagonalTotal M) (d+1) (d*u) :=
  count_addAll _ hu (fun i => hm i i)

end BoundaryDomains.FiniteVerify

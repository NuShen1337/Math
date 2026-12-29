import Theoretical.Foundations.FiniteTestCost.TotalLimit
import Theoretical.Foundations.FiniteTestCost.WeightedVertex

/-! # Uniform control of all stages of the supplied-table verifier -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r : ℝ} {b p q : ℕ} {U : Fin n → IntBlock d} {t : ℚ}

theorem full_budget (real : Bool) (E : Fin n → Fin n → Prop) (h : Height r b p q t U) :
    Budget (verify real E b p q t U) (verifierCount n d) (r^powerLimit d) := by
  unfold verify verifierCount allCount joinCount
  refine both_bound (each_bound fun i =>
    projection_bound real h.base h.order h.denominator (h.entries i)) ?_
  refine both_bound (verify_bound fun i j => ?_) (score_bound h)
  split
  · exact edge_bound h.base h.order h.denominator h.tolerance h.scale
      (h.entries i) (h.entries j)
  · exact (bit_bound _ _).widen (by unfold windowCount;omega) le_rfl

end BoundaryDomains.FiniteVerify

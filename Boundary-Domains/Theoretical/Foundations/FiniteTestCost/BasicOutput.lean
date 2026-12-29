import Theoretical.Foundations.FiniteTestCost.VectorGate

/-! # Recovering ordinary matrix operations from their traces -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem value_product (M N : IntBlock d) : (product M N).result = M * N := by
  refine Matrix.ext fun i j => ?_
  exact value_addAll (fun k => M i k * N k j)

theorem value_scale (c : GaussianInt) (M : IntBlock d) : (scaleBy c M).result = c • M := by
  rfl

theorem value_transpose (M : IntBlock d) : (transposeStar M).result = Mᴴ := by
  rfl

theorem value_difference (M N : IntBlock d) : (difference M N).result = M-N := by
  rfl

theorem value_total (M : IntBlock d) : (diagonalTotal M).result = M.trace :=
  value_addAll (fun i => M i i)

theorem same_value (M N : IntBlock d) : (sameMatrix M N).result = true ↔ M = N := by
  rw [sameMatrix,verify_value]
  simp only [bit,decide_eq_true_eq]
  exact ⟨fun h => Matrix.ext h,fun h => by rw [h];simp⟩

end BoundaryDomains.FiniteVerify

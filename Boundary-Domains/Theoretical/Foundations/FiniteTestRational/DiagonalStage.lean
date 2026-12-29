import Theoretical.Foundations.FiniteTestRational.StepIdentity

/-! # Each diagonal term omits exactly its own eigenvalue -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem iterate_diagonal (x : Fin d → ℝ) (k : ℕ) :
    iterateMatrix (diagonal fun i => (x i:ℂ)) k = diagonal (without x k) := by
  induction k with
  | zero => unfold without; simp [iterateMatrix,elementary_zero]
  | succ k ih =>
    rw [iterateMatrix,ih]
    exact diagonal_next x k

theorem iterate_equivariant (e : Square d ≃⋆ₐ[ℂ] Square d) (M : Square d) (k : ℕ) :
    iterateMatrix (e M) k = e (iterateMatrix M k) := by
  induction k with
  | zero => simp [iterateMatrix]
  | succ k ih =>
    rw [iterateMatrix,iterateMatrix,ih,map_sub,map_smul,map_one,map_smul,
      ← Matrix.trace_map e (M * iterateMatrix M k),map_mul]

end BoundaryDomains.FiniteTest

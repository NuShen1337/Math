import Theoretical.Foundations.FiniteTestRational.TraceStep

/-! # Trace times the identity minus a scaled matrix product -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem diagonal_next (x : Fin d → ℝ) (k : ℕ) :
    let P := (diagonal fun i => (x i:ℂ)) * diagonal (without x k)
    P.trace • (1 : Square d) - ((k+1:ℕ) : ℂ) • P = diagonal (without x (k+1)) := by
  dsimp only
  rw [diagonal_trace,diagonal_mul_diagonal,← diagonal_one,← diagonal_smul,
    ← diagonal_smul,diagonal_sub]
  apply congrArg diagonal
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,without,elementary_erase x univ (mem_univ i) k,
    Nat.factorial_succ]
  push_cast
  ring

end BoundaryDomains.FiniteTest

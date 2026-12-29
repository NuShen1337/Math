import Theoretical.Foundations.FiniteTestRational.DiagonalStage

/-! # Unitary invariance of the trace recursion -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem trace_coeff {M : Square d} (hm : M.IsHermitian) (k : ℕ) :
    traceTest M k = (↑((k+1).factorial) : ℂ) * ↑(elementary hm.eigenvalues univ (k+1)) := by
  let U := Unitary.conjStarAlgAut ℂ (Square d) hm.eigenvectorUnitary
  let X := diagonal fun i => (hm.eigenvalues i : ℂ)
  have he : M = U X := hm.spectral_theorem
  conv_lhs => rw [traceTest,he,iterate_equivariant,← map_mul,Matrix.trace_map]
  unfold X
  rw [iterate_diagonal,diagonal_trace]

end BoundaryDomains.FiniteTest

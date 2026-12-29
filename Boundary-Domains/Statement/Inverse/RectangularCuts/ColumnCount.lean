import Statement.Foundations.Experiments.Definitions

/-! # Counting singular directions through the column Gramian -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {m n k l : ℕ} {s t : ℝ}

def rectangularCount (A : Block ℂ m n) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => t^2 <
    (isHermitian_conjTranspose_mul_self A).eigenvalues i).card

end BoundaryDomains.Program

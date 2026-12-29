import Theoretical.Bounds.SchurResidual.ResidualEquivalent
import Paper.Bounds.SchurTest.ScreenCorrect

/-! # Schur elimination realizes the integer edge test at every threshold -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {d b p q n : ℕ} {U V : IntBlock d}

theorem residual_correct (P : IntBlock d) (n : ℕ) :
    residualCheck P n = true ↔ integerTest P n := by
  rw [residualCheck,inspect_iff (present_hermitian P n) (by simp),present_image,
    residual_iff,integer_criterion]

theorem edge_correct (U V : IntBlock d) (hb : 0 < b) (hq : 0 < q) :
    edgeCheck b p q U V = true ↔ ‖unpack b U * unpack b V‖ ≤ (p:ℝ)/q := by
  rw [edgeCheck,residual_correct,integral_edge U V hb hq]

end BoundaryDomains.Bounds.Schur

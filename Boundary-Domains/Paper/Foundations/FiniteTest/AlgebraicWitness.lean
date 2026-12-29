import Paper.Foundations.FiniteTest.RealFeasibility
import Theoretical.Foundations.FiniteTest.OrderCompletion

/-! # Algebraic coordinates at a capped optimum -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem sample_cap (real : Bool) (T : Graph) {z : ℚ}
    (hk : 0 < k) (hz : 0 ≤ z) :
    ∃ d, 0 < d ∧ d ≤ k ∧ ∃ P : Table (Fin T.n) d, Fits (field real) T.G.Adj z P ∧
      score P = capped (field real) T.G.Adj k z ∧
      ∀ a i j, IsAlgebraic ℚ (P a i j).re ∧ IsAlgebraic ℚ (P a i j).im := by
  obtain ⟨d,hd,hu,he⟩ := cap_attained T (field real) hk hz
  obtain ⟨P,hp,hv,ha⟩ := sample_order real T hd hz
  exact ⟨d,hd,hu,P,hp,hv.trans he,ha⟩

end BoundaryDomains.FiniteTest

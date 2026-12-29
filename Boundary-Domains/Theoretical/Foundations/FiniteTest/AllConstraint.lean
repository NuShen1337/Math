import Theoretical.Foundations.FiniteTest.VertexCheck
import Theoretical.Foundations.FiniteTest.EdgesCheck
import Theoretical.Foundations.FiniteTest.TraceFormula

/-! # All equalities encoded by the graph polynomial -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem check_formula (real : Bool) (x : Assignment) (T : Graph) (d : ℕ) (z t : ℚ) :
    (formula real T d z t).evaluate x = 0 ↔
      (∑ v, (decoded x T d v).trace.re) = (d:ℝ)*t + (slack.evaluate x)^2 ∧
      (∀ a, IsProjection (decoded x T d a) ∧
        ∀ i j, (field real).admits (decoded x T d a i j)) ∧
      ∀ a b, T.G.Adj a b →
        (productAt x T d a b)ᴴ * productAt x T d a b +
          (factorAt x d a.val b.val)ᴴ * factorAt x d a.val b.val =
            algebraMap ℝ (Square d) ((z:ℝ)^2) :=
  by
    have u := score_check x T d t
    have v := vertices_check real x d T
    have w := edges_check x T d z
    have h := plus_zero v.1 w.1
    exact (plus_zero u.1 h.1).2.trans (and_congr u.2 (h.2.trans (and_congr v.2 w.2)))

end BoundaryDomains.FiniteTest

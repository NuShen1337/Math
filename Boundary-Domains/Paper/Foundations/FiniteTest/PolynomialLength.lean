import Theoretical.Foundations.FiniteTest.LengthFormula
import Paper.Foundations.FiniteTest.RealFeasibility
import Theoretical.Foundations.FiniteTest.EncodeOrder

/-! # An effective polynomial-size reduction, with code lengths for rational data -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem real_reductions (real : Bool) (w : ℚ → ℕ) :
    ∃ f g : Query → Term, Run Zero f ∧ Run Zero g ∧
      ∀ (T : Graph) (D : ℕ) (z t : ℚ), 0 < D → 0 ≤ z →
        (ZeroExists (f (T,D,z,t)) ↔ (t:ℝ) ≤ optimum (field real) T.G.Adj D z) ∧
        (ZeroExists (g (T,D,z,t)) ↔ (t:ℝ) ≤ capped (field real) T.G.Adj D z) ∧
        (f (T,D,z,t)).weight w ≤ allowance (lengthBase w T.n D z t) 13 ∧
        (g (T,D,z,t)).weight w ≤ allowance (lengthBase w T.n D z t) 14 := by
  have hT : Run Zero (@Prod.fst Graph (ℕ × ℚ × ℚ)) := Run.fst
  have hD : Run Zero (fun p : Query => p.2.1) := Run.snd.left
  have hz : Run Zero (fun p : Query => p.2.2.1) := Run.snd.right.left
  have ht : Run Zero (fun p : Query => p.2.2.2) := Run.snd.right.right
  exact ⟨_,_,emit_formula real hT hD hz ht,emit_cap real hT hD hz ht,fun T D z t h h' =>
    ⟨formula_iff real T h h' t,caps_iff real T h h' t,
      formula_weight real T le_rfl le_rfl,cap_weight w T real D z t⟩⟩

theorem fixed_membership (real : Bool) (w : ℚ → ℕ) :
    ∃ f : Graph → Term, Run Zero f ∧ ∀ T,
      (ZeroExists (f T) ↔ (T.n : ℝ)/11 ≤
        optimum (field real) T.G.Adj (if real then 22 else 11) 0) ∧
      (f T).weight w ≤ allowance (lengthBase w T.n 22 0 ((T.n:ℚ)/11)) 13 := by
  let d : ℕ := if real then 22 else 11
  have hd : 0 < d := by unfold d; split <;> decide
  have hu : d ≤ 22 := by unfold d; split <;> decide
  refine ⟨_,emit_formula real (Run.id (A := Graph)) (Run.const d) (Run.const 0)
    (Run.id.order.toRat.qdiv (Run.const 11)),fun T =>
    ⟨?_,formula_weight real T le_rfl hu⟩⟩
  simpa using formula_iff real T hd (le_refl (0:ℚ)) ((T.n:ℚ)/11)

end BoundaryDomains.FiniteTest

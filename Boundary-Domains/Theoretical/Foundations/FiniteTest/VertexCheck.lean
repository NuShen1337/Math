import Statement.Foundations.FiniteTest.RealAssignment
import Theoretical.Foundations.FiniteTest.FormulaMatrices

/-! # Self-adjoint idempotence and the coefficient field -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (real : Bool) (x : Assignment) (d a : ℕ)

theorem field_check (A : ArrayExpr) :
    0 ≤ (if real then imag d A else Term.const 0).evaluate x ∧
    ((if real then imag d A else Term.const 0).evaluate x = 0 ↔
      ∀ i j, (field real).admits (mat x d A i j)) := by
  cases real
  · simp [field,Term.evaluate,Coeff.admits]
  · exact imag_zero x d A

theorem vertex_check :
    0 ≤ (vertexTest real d a).evaluate x ∧
    ((vertexTest real d a).evaluate x = 0 ↔
      IsProjection (mat x d (input a)) ∧
      ∀ i j, (field real).admits (mat x d (input a) i j)) := by
  have u := entries_zero x d (adj (input a)) (input a)
  have v := entries_zero x d (times d (input a) (input a)) (input a)
  have w := field_check real x d (input a)
  have h := plus_zero v.1 w.1
  have ht := plus_zero u.1 h.1
  have he := ht.2.trans (and_congr u.2 (h.2.trans (and_congr v.2 w.2)))
  rw [times_eval,adj_value] at he
  exact ⟨ht.1,he.trans ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,
    fun h => ⟨h.1.hermitian,h.1.idem,h.2⟩⟩⟩

theorem vertices_check (T : Graph) :
    0 ≤ (Term.total T.n (vertexTest real d)).evaluate x ∧
    ((Term.total T.n (vertexTest real d)).evaluate x = 0 ↔
      ∀ a, IsProjection (decoded x T d a) ∧
        ∀ i j, (field real).admits (decoded x T d a i j)) := by
  apply total_zero
  exact fun i => vertex_check real x d i.val

end BoundaryDomains.FiniteTest

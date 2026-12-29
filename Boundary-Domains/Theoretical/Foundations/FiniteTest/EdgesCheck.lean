import Statement.Foundations.FiniteTest.RealAssignment
import Theoretical.Foundations.FiniteTest.FormulaMatrices

/-! # The edge polynomial at each supported question pair -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (x : Assignment) (T : Graph) (d : ℕ) (z : ℚ)

theorem indexed_edge (a b : Fin T.n) :
    T.edge a.val b.val ↔ T.G.Adj a b :=
  ⟨fun ⟨_,_,e⟩ => e,fun e => ⟨a.isLt,b.isLt,e⟩⟩

theorem edge_check (a b : Fin T.n) :
    0 ≤ (edgesTest T d z a.val b.val).evaluate x ∧
    ((edgesTest T d z a.val b.val).evaluate x = 0 ↔ T.G.Adj a b →
      (productAt x T d a b)ᴴ * productAt x T d a b +
        (factorAt x d a.val b.val)ᴴ * factorAt x d a.val b.val =
          algebraMap ℝ (Square d) ((z:ℝ)^2)) := by
  by_cases he : T.G.Adj a b
  · have h := norm_zero_test x d (times d (input a.val) (input b.val)) (gram a.val b.val) z
    rw [times_eval] at h
    simp only [edgesTest,(indexed_edge T a b).mpr he,he,↓reduceIte,true_implies]
    exact h
  · simp [edgesTest,indexed_edge,he,Term.evaluate]

theorem edges_check :
    0 ≤ (Term.total T.n fun a => Term.total T.n (edgesTest T d z a)).evaluate x ∧
    ((Term.total T.n fun a => Term.total T.n (edgesTest T d z a)).evaluate x = 0 ↔
      ∀ a b, T.G.Adj a b →
        (productAt x T d a b)ᴴ * productAt x T d a b +
          (factorAt x d a.val b.val)ᴴ * factorAt x d a.val b.val =
            algebraMap ℝ (Square d) ((z:ℝ)^2)) := by
  apply total_zero
  intro a
  apply total_zero
  exact edge_check x T d z a

end BoundaryDomains.FiniteTest

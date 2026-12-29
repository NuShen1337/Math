import Statement.Inverse.RectangularPins.TestEntries
import Theoretical.Inverse.RectangularPins.WordOperations
import Theoretical.Inverse.RectangularPins.WordProducts
import Theoretical.Inverse.MomentAverage.FactorExpression

/-! # Evaluation commutes with all five equations and the inclusion of old variables -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

theorem map_pin_rows (A : Matrix J J V) (B : Matrix I J V)
    (C : Matrix (Fin l) (Fin l) V) (D : Matrix (J × Fin k) (Fin l) V)
    (E : Matrix (J × Fin k) (J × Fin k) V) (f : V → R) :
    f ∘ pinRows A B C D E =
      pinRows (A.map f) (B.map f) (C.map f) (D.map f) (E.map f) := by
  funext j
  rcases j with (j|j|j|j|j) <;> rfl

variable [Ring R] [StarRing R] [Algebra ℂ R]

theorem test_evaluation [Fintype I] [Fintype J] (X : V → R)
    (p : Pin I J (Expr V) k l u) (Z : Matrix I J (Expr V)) :
    ringValue (algebraMap ℂ R) X ∘ p.checks Z =
      (p.map (ringValue (algebraMap ℂ R) X)).residuals (Z.map (ringValue (algebraMap ℂ R) X)) := by
  simp only [Pin.checks,map_pin_rows,word_sub,word_adjoint,word_copies,word_one,word_product]
  rfl

theorem original_values (X : V ⊕ K → R) (Z : Matrix I J (Expr V)) :
    (Z.map (rename Sum.inl)).map (ringValue (algebraMap ℂ R) X) =
      Z.map (ringValue (algebraMap ℂ R) (X ∘ Sum.inl)) := by
  ext i j
  exact Moment.ring_rename X Sum.inl (Z i j)

end BoundaryDomains.RankRing

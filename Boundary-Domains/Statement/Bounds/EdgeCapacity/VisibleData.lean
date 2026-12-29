import Statement.Bounds.EdgeCapacity.CornerData
import Statement.Bounds.Panel.PanelSymbols
import Statement.Bounds.Panel.PanelEdge

/-! # Allowed measurements at a missing edge of a finite network -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

def Visible [Fintype J] (F : Coeff) (S : ProductList L J) (p t k : ℕ) (M : Square d) : Prop :=
  0 < d ∧ localized p M ∧ ∃ T : Table (Network S) d, Full (layout S) F T ∧
    coordinate (T (leftNode S)) ∧ Entries .rational (T (rightNode S)) ∧
    M = compress t k (T (leftNode S)) (T (rightNode S))

end BoundaryDomains.Bounds.Capacity

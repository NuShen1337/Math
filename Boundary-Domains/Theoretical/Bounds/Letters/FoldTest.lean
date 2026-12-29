import Theoretical.Bounds.Letters.EdgeTiles
import Theoretical.Bounds.Letters.GramTiles

/-! # The complete test list and its matrix sum of squares -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem expand_test [Fintype V] (D : Table (Letter V b k) s) (e : TestKey G b k) :
    (∑ i, piece D e i) = (4 : ℂ) • testValue (G := G) (cells D) e := by
  rcases e with ⟨h,l⟩|⟨e,i,j⟩
  · exact gram_tiles G D h l
  · exact edge_tiles D e i j

theorem sum_tests [Fintype V] (G : V → V → Prop) (Z : Cells V b k s) :
    (∑ e : TestKey G b k, (testValue Z e)ᴴ * testValue Z e) = defect G Z := by
  simp only [TestKey,Fintype.sum_sum_type,Fintype.sum_prod_type,testValue,defect]

end BoundaryDomains.Bounds.Capacity

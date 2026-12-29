import Theoretical.Bounds.Letters.InputAverage

/-! # Expansion of every edge residual into four products -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem edge_tiles [Fintype V] (D : Table (Letter V b k) s) (e : Edge G) (i j : Slot b k) :
    (∑ p : Tag V b, piece (G := G) D (.inr (e,i,j)) p) = (4 : ℂ) • cross (cells D) e i j := by
  let a : TestKey G b k := .inr (e,i,j)
  have hz (p : V × Fin b) : (∑ x : Bool, ∑ y : Bool, piece D a (some p,x,y)) = 0 := by
    exact cancel_pair (1 : Square s)
  have he : (∑ x : Bool, ∑ y : Bool, piece D a (none,x,y)) =
      (4 : ℂ) • cross (cells D) e i j :=
    four_products (fun x => D (e.val.1,i,x)) (fun y => D (e.val.2,j,y))
  change (∑ p, piece D a p) = _
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp only [Fintype.sum_prod_type,hz,sum_const_zero,add_zero,he]

end BoundaryDomains.Bounds.Capacity

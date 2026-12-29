import Theoretical.Bounds.Expansion.SignedProduct
import Theoretical.Bounds.Letters.FoldTest
import Theoretical.Bounds.Letters.TileReading

/-! # The cross Gram block is precisely sixteen times the positive defect -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem four_square (A : Square s) :
    ((4 : ℂ) • A)ᴴ * ((4 : ℂ) • A) = (16 : ℂ) • (Aᴴ*A) := by
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  norm_num

theorem energy_expansion [Fintype V] {n : ℕ} {X : Table (Symbol (Letter V b k)) s}
    (h : Action F (listFor G b k n) X) :
    bill (listFor G b k n) X = (16 : ℂ) • defect G (cells (plain X)) := by
  refine (bill_read (A := outputs G b k n) h).trans ((signed_bill G (plain X) n).trans ?_)
  rw [← sum_tests,Finset.smul_sum]
  exact sum_congr rfl fun e _ => by rw [expand_test,four_square]

end BoundaryDomains.Bounds.Capacity

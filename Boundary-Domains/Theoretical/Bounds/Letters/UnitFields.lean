import Statement.Bounds.Letters.MomentData
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Field and unitarity of all named products -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem tile_field (hd : Feasible F D) (p : Tile H) : Entries F (tileVal D p) := by
  rcases p with _|⟨a,b⟩
  · exact Entries.one F
  · have ha : Entries F (D a) := (hd a).2
    exact ha.star.mul (hd b).2

theorem tile_unit (hd : Feasible F D) (p : Tile H) : tileVal D p ∈ unitary (Square s) := by
  rcases p with _|⟨a,b⟩
  · exact (unitary (Square s)).one_mem
  · exact (unitary (Square s)).mul_mem (Unitary.star_mem (hd a).1) (hd b).1

theorem evaluate_field (hd : Feasible F D) (a : Symbol H) : Entries F (evaluate D a) := by
  rcases a with (_|⟨x,_|_⟩)|(p|⟨p,q⟩)
  · exact Entries.one F
  · exact (hd x).2
  · exact Entries.star (A := D x) (hd x).2
  · exact tile_field hd p
  · exact (tile_field hd p).star.mul (tile_field hd q)

theorem evaluate_unit (hd : Feasible F D) (a : Symbol H) :
    evaluate D a ∈ unitary (Square s) := by
  rcases a with (_|⟨x,_|_⟩)|(p|⟨p,q⟩)
  · exact (unitary (Square s)).one_mem
  · exact (hd x).1
  · exact Unitary.star_mem (hd x).1
  · exact tile_unit hd p
  · exact (unitary (Square s)).mul_mem (Unitary.star_mem (tile_unit hd p)) (tile_unit hd q)

end BoundaryDomains.Bounds.Capacity

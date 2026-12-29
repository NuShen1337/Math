import Statement.Foundations.Coefficients.EntriesData
import Mathlib.Analysis.Matrix.Order

/-! # Column slots, the two residual families and their sum of squares -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

abbrev Vec (s : ℕ) := EuclideanSpace ℂ (Fin s)

abbrev Slot (b k : ℕ) := Fin b × Fin k

abbrev Cells (V : Type) (b k s : ℕ) := V → Slot b k → Square s

abbrev Edge (G : V → V → Prop) := {e : V × V // G e.1 e.2}

def gram [Fintype V] (Z : Cells V b k s) (h l : Fin k) : Square s :=
  ∑ i, ∑ j : Fin b, (Z i (j,h))ᴴ * Z i (j,l)

def residue [Fintype V] (Z : Cells V b k s) (h l : Fin k) : Square s :=
  gram Z h l - if h = l then 1 else 0

def cross (Z : Cells V b k s) (e : Edge G) (i j : Slot b k) : Square s :=
  (Z e.val.1 i)ᴴ * Z e.val.2 j

def defect [Fintype V] (G : V → V → Prop) (Z : Cells V b k s) : Square s :=
  (∑ h, ∑ l, (residue Z h l)ᴴ * residue Z h l) +
    ∑ e : Edge G, ∑ i, ∑ j, (cross Z e i j)ᴴ * cross Z e i j

def spread [Fintype I] (C : I → Square s) : Square s :=
  ∑ i, C i * (C i)ᴴ

def part (Z : Cells V b k s) (L : Square s) (v : V) (i : Slot b k) : Square s :=
  Z v i * L

def row (Z : Cells V b k s) (x : Fin k → Vec s) (i : V) (j : Fin b) : Vec s :=
  ∑ h, toEuclideanLin (Z i (j,h)) (x h)

def energy [Fintype I] (x : I → Vec s) : ℝ := ∑ h, ‖x h‖ ^ 2

end BoundaryDomains.Bounds.Capacity

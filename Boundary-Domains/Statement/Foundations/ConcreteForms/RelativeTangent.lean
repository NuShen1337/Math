import Statement.Foundations.Groups.GroupData
import Mathlib.Analysis.Matrix.Order

/-! # Hermitian tangents in the coordinates of the central form -/

noncomputable section
namespace BoundaryDomains.Forms

open RankCost Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {A B C : Sq d}

/-- The positive square root in the fixed matrix order. -/
abbrev frameRoot (A : Sq d) : Sq d := CFC.sqrt A

def relativeTangent (A B : Sq d) : Sq d :=
  1 - CFC.sqrt A * (A+B)⁻¹ * CFC.sqrt A - CFC.sqrt A * (A+B)⁻¹ * CFC.sqrt A

def frobeniusSquare (X : Sq d) : ℝ :=
  (Xᴴ * X).trace.re

def projectedTangent {G : Type} [Group G] [Fintype G]
    (ρ : G →* Sq d) (A B C : Sq d) : Sq d :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g, pull (CFC.sqrt A * ρ g * (CFC.sqrt A)⁻¹)
    (relativeTangent A B + relativeTangent A C)

end BoundaryDomains.Forms

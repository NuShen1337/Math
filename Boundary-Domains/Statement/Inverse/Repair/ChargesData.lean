import Statement.Inverse.Repair.FrameData
import Statement.Inverse.GraphScore.SharpData

/-! # Substitution in the private frame and the total loss -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

def substitute (L : J → Row V) (P : Table (Node L) d) (X : Table J d) (j : J) :
    Table Axis d := fun i => if i = 0 then X j else P (otherAxis L j i)

def totalLoss [Fintype J] (L : J → Row V) (P : Table (Node L) d) : ℕ :=
  ∑ j, missing L P j

def primaryWeight (J : Type) [Fintype J] := 2^100 * (1 + Fintype.card J)

end BoundaryDomains.Compiler

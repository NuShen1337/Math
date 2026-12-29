import Statement.Inverse.Compiler.AxisData
import Statement.Foundations.Groups.GroupData
import Statement.Foundations.Reader.CliqueData

/-! # Embedding the eleven ranges into one square synthesis matrix -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {P : Table Axis d} {V₀ : Forms.Frame (11*d)} {B : Square (11*d)}

def liftAxis (P : Table Axis d) (i : Axis) := standard d i * P i

def synth (P : Table Axis d) : Square (11*d) :=
  standard d 0 * (∑ i, liftAxis P i)ᴴ

def firstSpace (d : ℕ) := spaces (standard d) 0

def backed (P : Table Axis d) (V₀ : Forms.Frame (11*d)) (i : Axis) :=
  (standard d 0)ᴴ * V₀.val * liftAxis P i

def corrected (P : Table Axis d) (V₀ : Forms.Frame (11*d)) : Table Axis d :=
  fun i => plane (backed P V₀ i)

def completeAt (P : Table Axis d) (k : Axis) : Table Axis d :=
  fun i => if i = k then P i + (1 - ∑ j, P j) else P i

end BoundaryDomains.Compiler

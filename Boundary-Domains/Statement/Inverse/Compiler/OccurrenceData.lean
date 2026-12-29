import Statement.Foundations.Reader.ReaderData

/-! # A vertex for each occurrence of a name -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}

def byOccurrence (E : V → V → Prop) (f : W → V) (x y : W) : Prop := E (f x) (f y)

def byName (f : W → V) (T : Table W d) (v : V) : Set (Square d) :=
  {P | P = 0 ∨ ∃ w, f w = v ∧ T w = P}

end BoundaryDomains.Compiler

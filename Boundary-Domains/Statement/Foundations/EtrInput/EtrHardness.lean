import Statement.Foundations.EtrInput.FiniteVariables

/-! # The ETR-INV source result in ordinary binary syntax -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

/-- The cited reduction specialized to one rational polynomial equation.
Its output consists of bounded variables with equations x = 1, x+y = z
and xy = 1. No numbering bound is imposed on the names. -/
def OrdinaryInversion : Prop :=
  ∃ f : Arithmetic → Rows, Nonempty (Turing.TM2ComputableInPolyTime text write f) ∧
    ∀ p, finiteRoot p ↔ finiteInversion (f p)

end BoundaryDomains.EtrInput

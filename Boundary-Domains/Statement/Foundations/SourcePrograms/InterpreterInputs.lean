import Mathlib.Computability.PartrecCode

/-! # Program inputs and finite witnesses for halting -/

noncomputable section
namespace BoundaryDomains.Effective

open Nat.Partrec Denumerable Encodable

/-- The universal interpreter with an explicit natural input. Input zero
is reserved for running a program on a blank tape. -/
def programHalts (c n : ℕ) : Prop := (Code.eval (ofNat Code c) n).Dom

/-- A halting sentence with a finite computation witness. -/
def haltingSentence (c n : ℕ) : Prop :=
  ∃ t, (Code.evaln t (ofNat Code c) n).isSome = true

end BoundaryDomains.Effective

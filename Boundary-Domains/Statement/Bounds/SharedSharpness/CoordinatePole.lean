import Statement.Bounds.LocalSmith.LocalPowers

/-! # One simple pole on one prescribed input coordinate -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

def coordinatePole (p : ℕ) (i : Fin d) : Block ℚ d d :=
  diagonal (fun j => if j = i then (p : ℚ)⁻¹ else 0)

end BoundaryDomains.Bounds.LocalIndex

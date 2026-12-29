import Statement.Inverse.Shortening.EquationData
import Mathlib.Data.Nat.Size

/-! # Size of an explicitly listed row with binary rational coefficients -/

noncomputable section
namespace BoundaryDomains.Short

open Finset
open scoped Classical

variable {I V : Type} [Fintype I] (S : I → Term V)

def digits : ℕ := (∑ i, (S i).1.den.size) +
  (∑ i, (S i).1.num.natAbs.size) + Fintype.card I

def spelling : ℕ := 1 + digits S + ∑ i, (S i).2.length

end BoundaryDomains.Short

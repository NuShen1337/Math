import Statement.Bounds.LocalIndex.SmithData
import Statement.Bounds.LocalSmith.LocalPowers

/-! # Zero extension of a sorted list of nonzero integer pivots -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

def extendPivots (d : ℕ) (a : Fin r → ℤ) : Fin d → ℤ :=
  fun i => if h : i.val < r then a ⟨i.val,h⟩ else 0

def extendExponents (d : ℕ) (k : Fin r → ℤ) : Fin d → Option ℤ :=
  fun i => if h : i.val < r then some (k ⟨i.val,h⟩) else none

end BoundaryDomains.Bounds.LocalIndex

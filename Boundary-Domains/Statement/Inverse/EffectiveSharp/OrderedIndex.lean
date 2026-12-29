import Mathlib.Data.Fintype.Sort
import Mathlib.Logic.Encodable.Basic

/-! # Numbering a finite type by increasing code -/

namespace BoundaryDomains.Compiler

def orderedIndex (α : Type) [Fintype α] [Encodable α] : α ≃ Fin (Fintype.card α) :=
  letI := LinearOrder.lift' (Encodable.encode (α := α)) Encodable.encode_injective
  (monoEquivOfFin α rfl).toEquiv.symm

end BoundaryDomains.Compiler

import Theoretical.Inverse.EffectiveOrder.CodedRows
import Paper.Inverse.Paths.GateSheet

/-! # Short rows in the order used by the computation -/

namespace BoundaryDomains.Compiler

open Short Program Matrix

variable {V J : Type} {m : ℕ}

theorem gateRecord_value (g : Gate V) (X : Table V m) :
    (gateRecord g).value X = eval X g.term := by
  rw [← row_identity]
  exact (sum_finite_list (signedProduct X) g.letters).symm

theorem numbered_row [Fintype J] [IndexOrder J] (L : J → Expr V)
    (j : Fin (rows L).length) (X : Table (Wires L) m) :
    (tableOf (equations L) j).value X = eval X (shorten L j) :=
  gateRecord_value ((rows L).get j) X

end BoundaryDomains.Compiler

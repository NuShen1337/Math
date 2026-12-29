import Statement.Inverse.EffectiveOrder.DecodeInputs
import Theoretical.Inverse.EffectiveOrder.ChangeCount

/-! # Equality of the computed and abstract lists -/

namespace BoundaryDomains.Short

variable {V J I : Type}

theorem averageTree_eq [Encodable I] [Fintype I] [IndexOrder I] [DecidableEq V]
    (S : I → Term V) : averageTree S = average S := by
  let := productCode S
  let := Encodable.decidableEqOfEncodable (Bundle (chains S))
  exact runTree_eq _ _

theorem rowCircuit_eq [DecidableEq V] (f : Program.Expr V) :
    rowCircuit f = oneEquation f := by
  rw [rowCircuit, averageTree_eq]
  rfl

theorem circuits_eq [DecidableEq V] (f : J → Program.Expr V) :
    circuits f = equations f := by
  funext i
  exact rowCircuit_eq (f i)

end BoundaryDomains.Short

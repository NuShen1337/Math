import Theoretical.Hierarchy.Field.RawResidueQueryModel
import Theoretical.Hierarchy.Field.BinaryResidueClockModel

namespace NPOracle.OracleDecision

def mapQueries {Q R A : Type} (encode : Q → R) : OracleDecision Q A → OracleDecision R A
  | .result a => .result a
  | .ask q next => .ask (encode q) (fun b => mapQueries encode (next b))

end NPOracle.OracleDecision

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.CoordinateCircuit BinarySumCheckField

/-- Standalone bit strings on every explicit query of the constructed
finite-field checker. Illegal serialized query encodings are never sent. -/
def rawConstructedDecision (cs : List Constraint) (rounds : Nat)
    (history : List (Coefficients (width rounds (degreeBound cs))))
    (tape : Fin rounds → Coefficients (width rounds (degreeBound cs)))
    (claim : Coefficients (width rounds (degreeBound cs))) : Option (OracleDecision (List Bool) Bool) := do
  let modulus ← checkerModulus rounds (degreeBound cs)
  let nodes := selectNonzeroNodes (width rounds (degreeBound cs)) (degreeBound cs)
  pure ((encodedCheckerDecision modulus cs nodes history tape claim).mapQueries encodeParityCircuit)

end NPOracle.BinaryResidue

import Theoretical.Hierarchy.Field.BinaryResidueCircuitModel
import Theoretical.Hierarchy.Field.BinarySumCheckFieldModel

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit BinarySumCheckField

/-- Drop the first (zero) vector and take successive encoded interpolation
points without any noncomputable selection. -/
def selectNonzeroNodes (h degree : Nat) (i : Fin (degree + 1)) : Coefficients h :=
  (coefficientVectors h).tail[i.val]?.getD (fun _ => 0)

def checkerModulus (rounds degree : Nat) : Option (Coefficients (width rounds degree)) :=
  findMonicIrreducible (width rounds degree)

/-- Run the coefficient checker with the searched modulus and the
enumerated interpolation points determined by its size parameters. -/
def runConstructedChecker (cs : List Constraint) (rounds : Nat)
    (candidate : ParityCircuitOracle)
    (history : List (Coefficients (width rounds (degreeBound cs))))
    (tape : Fin rounds → Coefficients (width rounds (degreeBound cs)))
    (claim : Coefficients (width rounds (degreeBound cs))) : Option Bool := do
  let modulus ← checkerModulus rounds (degreeBound cs)
  let nodes := selectNonzeroNodes (width rounds (degreeBound cs)) (degreeBound cs)
  pure (passesSamples modulus cs nodes (fun past remaining j =>
    queryResidueSample modulus cs candidate past remaining (nodes j)) history tape claim)

end NPOracle.BinaryResidue

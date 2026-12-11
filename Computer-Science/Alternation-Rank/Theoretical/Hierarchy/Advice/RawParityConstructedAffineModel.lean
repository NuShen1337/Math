import Theoretical.Hierarchy.Advice.RawParityAffineModel
import Theoretical.Hierarchy.Field.ConstructedResidueCheckerModel
import Theoretical.Hierarchy.Field.CertifiedCoordinateCheckerModel

namespace NPOracle.RawParityWitnessVerifierTM

open BinaryResidue LocalArithmetization BinarySumCheckField

def selectedParityFieldWidth (length : Nat) : Nat := width length (degreeBound (parityConstraints length))

def selectedParityModulus (length : Nat) : Option (Coefficients (selectedParityFieldWidth length)) :=
  checkerModulus length (degreeBound (parityConstraints length))

def selectedParityNodes (length : Nat) : Fin (degreeBound (parityConstraints length) + 1) → Coefficients (selectedParityFieldWidth length) :=
  selectNonzeroNodes (selectedParityFieldWidth length) (degreeBound (parityConstraints length))

def affineDecisionTree {Q : Type} {slots : Nat} (query : Fin slots → Q)
    (output : (Fin slots → Bool) → Bool) : OracleDecision Q Bool :=
  OracleDecision.andThen (fun answer => .result (output answer))
    (OracleDecision.collect slots (fun slot => .ask (query slot) .result))

def constructedAffineDecision (word : List Bool) (direction : Fin word.length → Coefficients (selectedParityFieldWidth word.length)) :
    Option (OracleDecision (List Bool) Bool) := do
  let modulus ← selectedParityModulus word.length
  let nodes := selectedParityNodes word.length
  pure (affineDecisionTree (parityAffineQueries word.length modulus nodes word.get direction)
    (parityAffineOutput word.length modulus nodes))

end NPOracle.RawParityWitnessVerifierTM

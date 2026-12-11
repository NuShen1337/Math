import Theoretical.Hierarchy.Field.BinaryResidueModel
import Mathlib.RingTheory.AdjoinRoot

namespace NPOracle.BinaryResidue

open BinaryIrreducible

abbrev Residue {h : Nat} (modulus : Coefficients h) := AdjoinRoot (monicCandidate h modulus)

noncomputable def quotientValue {h : Nat} (modulus v : Coefficients h) : Residue modulus :=
  AdjoinRoot.mk (monicCandidate h modulus) (polynomialOfVector h v)

def oneCoeffs (h : Nat) : Coefficients h := fun i => if i.val = 0 then 1 else 0

def mulEqualsOne {h : Nat} (modulus a b : Coefficients h) : Bool :=
  let product := multiply modulus a b
  (List.ofFn (fun i : Fin h => decide (product i = oneCoeffs h i))).all id

/-- Search the finite residue space for a multiplicative inverse. -/
def findInverse {h : Nat} (modulus a : Coefficients h) : Option (Coefficients h) :=
  (coefficientVectors h).find? (mulEqualsOne modulus a)

def inverse {h : Nat} (modulus a : Coefficients h) : Coefficients h :=
  (findInverse modulus a).getD (fun _ => 0)

end NPOracle.BinaryResidue

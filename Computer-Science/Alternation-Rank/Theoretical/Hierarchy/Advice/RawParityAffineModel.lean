import Theoretical.Hierarchy.Advice.RawParityFixedTopologyModel
import Theoretical.Hierarchy.Field.RawResidueQueryModel

namespace NPOracle.RawParityWitnessVerifierTM

open BinaryResidue LocalArithmetization

def parityConstraints (n : Nat) : List Constraint := (parityGateCircuit n).constraints

def parityTailWidth (n : Nat) : Nat := n + (parityGateCircuit n).gateCount

def encodedBit (h : Nat) (b : Bool) : Coefficients h := if b then oneCoeffs h else fun _ => 0

def affinePointCode {h n : Nat} (modulus : Coefficients h) (x : Transcript n)
    (node : Coefficients h) (direction : Fin n → Coefficients h) : Fin n → Coefficients h :=
  fun i => add (encodedBit h (x i)) (multiply modulus node (direction i))

def parityPointQuery {h : Nat} (n : Nat) (modulus : Coefficients h) (point : Fin n → Coefficients h) (i : Fin h) : List Bool :=
  rawResidueQuery (parityTailWidth n) modulus i (parityConstraints n) (List.ofFn point)

def parityAffineQueries {h : Nat} (n : Nat) (modulus : Coefficients h)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Coefficients h) (source : Transcript n)
    (direction : Fin n → Coefficients h) (slot : Fin ((degreeBound (parityConstraints n) + 1) * h)) : List Bool :=
  let ⟨j, i⟩ := finProdFinEquiv.symm slot
  parityPointQuery n modulus (affinePointCode modulus source (nodes j) direction) i

def unpackParityPoint {h : Nat} (answer : Fin h → Bool) : Coefficients h := fun i => bit (R := ZMod 2) (answer i)

/-- Recover the answer by evaluating the reconstructed line polynomial
at zero and reading the constant coefficient in the binary field basis. -/
def parityAffineOutput {h : Nat} (n : Nat) (modulus : Coefficients h)
    (nodes : Fin (degreeBound (parityConstraints n) + 1) → Coefficients h)
    (answers : Fin ((degreeBound (parityConstraints n) + 1) * h) → Bool) : Bool :=
  if pos : 0 < h then
    coefficientBit ((interpolateValue modulus nodes (fun j => unpackParityPoint (fun i => answers (finProdFinEquiv (j, i))))
      (fun _ => 0)) ⟨0, pos⟩)
  else false

end NPOracle.RawParityWitnessVerifierTM

import Theoretical.Hierarchy.Field.BinaryResidueEncodingModel
import Theoretical.Hierarchy.Field.CoordinateSumCheckModel

namespace NPOracle.BinaryResidue

def subtract {h : Nat} (a b : Coefficients h) : Coefficients h := fun i => a i - b i

def sumCodes {h : Nat} (xs : List (Coefficients h)) : Coefficients h :=
  xs.foldr add (fun _ => 0)

def productCodes {h : Nat} (modulus : Coefficients h) (xs : List (Coefficients h)) : Coefficients h :=
  xs.foldr (multiply modulus) (oneCoeffs h)

/-- Evaluate a Lagrange interpolant without expanding its polynomial.
The coefficient vector for the field modulus is fixed throughout. -/
def interpolateValue {h D : Nat} (modulus : Coefficients h)
    (nodes samples : Fin (D + 1) → Coefficients h) (point : Coefficients h) : Coefficients h :=
  sumCodes (List.ofFn fun i =>
    multiply modulus (samples i) (productCodes modulus (List.ofFn fun j =>
      if j = i then oneCoeffs h else multiply modulus
        (inverse modulus (subtract (nodes i) (nodes j))) (subtract point (nodes j)))))

end NPOracle.BinaryResidue

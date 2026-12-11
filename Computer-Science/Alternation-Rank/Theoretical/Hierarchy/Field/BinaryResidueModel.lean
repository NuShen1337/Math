import Theoretical.Hierarchy.Field.BinaryIrreducibleModel

namespace NPOracle.BinaryResidue

open BinaryIrreducible

abbrev Coefficients (h : Nat) := Fin h → ZMod 2

def lowerCoeff {h : Nat} (v : Coefficients h) (i : Nat) : ZMod 2 :=
  if hi : i < h then v ⟨i, hi⟩ else 0

def productCoeff {h : Nat} (a b : Coefficients h) (k : Nat) : ZMod 2 :=
  (List.ofFn (fun i : Fin (k + 1) => lowerCoeff a i * lowerCoeff b (k - i))).sum

/-- Remove the term of degree `h + shift` by subtracting a scalar multiple
of the shifted monic modulus. -/
def cancelCoeff {h : Nat} (modulus : Coefficients h) (shift : Nat)
    (coeffs : Nat → ZMod 2) : Nat → ZMod 2 :=
  let leading := coeffs (h + shift)
  fun i => coeffs i - leading * (if shift ≤ i then encodedCoeff modulus (i - shift) else 0)

def reduceCoeffs {h : Nat} (modulus : Coefficients h) : Nat → (Nat → ZMod 2) → Nat → ZMod 2
  | 0, coeffs => coeffs
  | shift + 1, coeffs => reduceCoeffs modulus shift (cancelCoeff modulus shift coeffs)

def add {h : Nat} (a b : Coefficients h) : Coefficients h := fun i => a i + b i

/-- Multiplication uses convolution followed by descending coefficient
reduction. The array contains only coefficients below the monic modulus degree. -/
def multiply {h : Nat} (modulus a b : Coefficients h) : Coefficients h :=
  let reduced := reduceCoeffs modulus h (productCoeff a b)
  fun i => reduced i

end NPOracle.BinaryResidue

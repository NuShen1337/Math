import Theoretical.Hierarchy.Field.CoordinateSumCheckModel

open scoped Polynomial

namespace NPOracle.LocalArithmetization

/-- The low-degree extension on the public input wires, with remaining
Boolean slots reserved for the witness and gate values. -/
def inputValue {F : Type} [Field F] {n : Nat} (cs : List Constraint) (witnessSlots : Nat)
    (x : Fin n → F) : F :=
  SumCheck.partialSum (traceValue cs) (List.ofFn x) witnessSlots

noncomputable def inputLinePolynomial {F : Type} [Field F] {n : Nat}
    (cs : List Constraint) (witnessSlots : Nat) (x direction : Fin n → F) : F[X] :=
  booleanTailSum (traceValue cs)
    (List.ofFn fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (direction i)) witnessSlots

/-- Interpolate the responses to the nonzero line samples back to zero.
Each sampled evaluation sees its index, its field input, and a random tape. -/
noncomputable def recoverFromLine {F Tape : Type} [Field F] {n D : Nat}
    (nodes : Fin (D + 1) → F)
    (response : Fin (D + 1) → (Fin n → F) → Tape → F)
    (x direction : Fin n → F) (tape : Tape) : F :=
  (sampleInterpolation nodes (fun j => response j (fun i => x i + nodes j * direction i) tape)).eval 0

end NPOracle.LocalArithmetization

import Theoretical.Hierarchy.Field.CoordinateCircuitCompilerModel

namespace NPOracle.LocalArithmetization.CoordinateCircuit

abbrev ParityCircuitOracle := (n : Nat) → BooleanCircuit n → Bool

/-- Each checker message uses an ordinary Boolean circuit for each sampled
point and each binary coordinate. Its only access to the candidate is through
that circuit's proposed parity. -/
def circuitQueryBit {F : Type} [Field F] [DecidableEq F]
    {h : Nat} (field : List F) (code : F ≃ (Fin h → Bool))
    (coords : Fin h → F →+ ZMod 2) (cs : List Constraint)
    (candidate : ParityCircuitOracle) (history : List F) (remaining : Nat) (z : F)
    (i : Fin h) : Bool :=
  candidate _ (compiledCircuit remaining field code (coords i) cs (history ++ [z]))

end NPOracle.LocalArithmetization.CoordinateCircuit

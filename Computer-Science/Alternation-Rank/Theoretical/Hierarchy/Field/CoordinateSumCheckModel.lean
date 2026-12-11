import Theoretical.Hierarchy.Field.LocalArithmetizationModel
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs

open scoped BigOperators Polynomial

namespace NPOracle.LocalArithmetization

/-- The number of Boolean completions on which one additive binary
coordinate of the directly evaluated constraint product is nonzero. -/
def coordinateTailCount {F : Type} [Field F] (coord : F →+ ZMod 2)
    (cs : List Constraint) (history : List F) : Nat → Nat
  | 0 => (coord (traceValue cs history)).val
  | r + 1 => coordinateTailCount coord cs (history ++ [0]) r +
    coordinateTailCount coord cs (history ++ [1]) r

/-- Lagrange interpolation on D+1 fixed field points. -/
noncomputable def sampleInterpolation {F : Type} [Field F] {D : Nat}
    (nodes samples : Fin (D + 1) → F) : F[X] :=
  ∑ i, Polynomial.C (samples i) *
    ∏ j ∈ Finset.univ.erase i,
      Polynomial.C ((nodes i - nodes j)⁻¹) * (Polynomial.X - Polynomial.C (nodes j))

/-- Each sample is reconstructed from bit coordinates in a fixed basis.
The candidate may depend on the previous challenges but not the next one. -/
noncomputable def coordinateProver {F I : Type} [Field F] [Module (ZMod 2) F] [Fintype I]
    {D : Nat} (basis : Module.Basis I (ZMod 2) F) (nodes : Fin (D + 1) → F)
    (queryBit : List F → Nat → F → I → Bool) (total : Nat) (history : List F) : F[X] :=
  sampleInterpolation nodes fun j =>
    ∑ i, (bit (R := ZMod 2) (queryBit history (total - (history.length + 1)) (nodes j) i)) • basis i

end NPOracle.LocalArithmetization

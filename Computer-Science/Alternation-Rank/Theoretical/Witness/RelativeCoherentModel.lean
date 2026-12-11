import Theoretical.Witness.RelativeEnumerationModel
import Theoretical.Witness.QuantumOracleCircuitModel

namespace NPOracle.OracleDiagonal.Relative.Coherent

open QuantumOracleCircuit QuantumQuery.GateCircuit

/-- The outer query width is the same in every basis state. The
verifier's own time depends on the length after address decoding. -/
structure Frame where
  bound : Nat
  remaining : Nat
  cpu : Relative.State

def resume (V : Verifier) (f : Frame) : ClockedVerifier.Action Frame :=
  let next := fun c => Frame.mk f.bound (f.remaining-1) c
  match verifierStep V.code f.bound f.cpu with
  | .halt b => .halt b
  | .continueAt d => if f.remaining = 0 then .halt false else .continueAt (next d)
  | .choose y n => if f.remaining = 0 then .halt false else .choose (next y) (next n)
  | .ask w y n => if f.remaining = 0 ∨ f.bound < w.length then .halt false
      else .ask w (next y) (next n)

def library (V : Verifier) : VerifierLibrary Unit Frame where
  step _ := resume V
  initial _ w := let t := V.clock.eval w.length; ⟨t,t,⟨0,[w]⟩⟩
  time _ n := V.clock.eval n
  space _ n := V.clock.eval n

end NPOracle.OracleDiagonal.Relative.Coherent

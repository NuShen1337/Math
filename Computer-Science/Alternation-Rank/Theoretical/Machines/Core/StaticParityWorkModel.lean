import Theoretical.Machines.Core.StaticParityModel

namespace NPOracle.StaticParity

open AdaptiveParityFlatten

/-- Expose the selected sub-verifier calls. A dummy branch checks only its
canonical zero bits and incurs no recursive verifier call. -/
def evaluateWork {q width : Nat} (verify : Fin q → Transcript width → Bool × Nat) (output : Transcript q → Bool)
    (witness : Transcript (arity q width)) : Bool × Nat :=
  let bits (pos : BitPosition (fun _ : Fin q => width)) := witness (positionEquiv q width pos)
  let (guesses, blocks) := decode bits
  let results (i : Fin q) :=
    if (blocks i).1 then verify i (blocks i).2
    else (!guesses i && (List.ofFn (blocks i).2).all (!·), 0)
  (output guesses && (List.ofFn fun i => (results i).1).all id, ∑ i, (results i).2)

end NPOracle.StaticParity

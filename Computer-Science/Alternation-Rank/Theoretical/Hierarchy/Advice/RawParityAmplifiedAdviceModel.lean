import Theoretical.Hierarchy.Advice.RawParityTimedAffineModel
import Theoretical.Machines.SAT.RawSATBatchRepeatModel

namespace NPOracle.RawParityWitnessVerifierTM

open LocalArithmetization RawSATBatch

def parityErrorDenominator (n h : Nat) : Nat := 100 * (degreeBound (parityConstraints n) + 1) * h

def parityRepeats (n h : Nat) : Nat := 2 * amplificationCopies (parityErrorDenominator n h)

abbrev ParityRepeatTape (n h coins : Nat) := Fin (parityRepeats n h) → Fin coins → Bool

def amplifiedParitySimulator {coins slots : Nat} (n h : Nat) (sim : TimedSimulator coins slots) :
    ParityBatchSimulator (ParityRepeatTape n h coins) (sim.queryLength.eval (parityCoordinateWordBound n h)) (parityRepeats n h * slots) :=
  (sim.simulator.repeat (amplificationCopies (parityErrorDenominator n h))).typed
    (sim.queryLength.eval (parityCoordinateWordBound n h))

end NPOracle.RawParityWitnessVerifierTM

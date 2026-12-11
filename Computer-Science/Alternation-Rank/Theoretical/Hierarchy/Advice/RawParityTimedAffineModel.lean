import Theoretical.Machines.SAT.RawSATBatchModel
import Theoretical.Hierarchy.Advice.RawParityAffineAdviceModel

namespace NPOracle.RawParityWitnessVerifierTM

open BinaryResidue LocalArithmetization

def parityCoordinateWordBound (n h : Nat) : Nat :=
  rawQueryWordBound (parityTailWidth n) (parityConstraints n).length h (2 ^ h)

def timedParitySimulator {coins slots : Nat} (n h : Nat) (sim : RawSATBatch.TimedSimulator coins slots) :
    ParityBatchSimulator (Fin coins → Bool) (sim.queryLength.eval (parityCoordinateWordBound n h)) slots :=
  sim.simulator.typed (sim.queryLength.eval (parityCoordinateWordBound n h))

def pointRawSATQueries {h coins slots : Nat} (n : Nat) (modulus : Coefficients h)
    (e : Coefficients h ≃ Residue modulus) (sim : RawSATBatch.TimedSimulator coins slots)
    (point : Fin n → Residue modulus) (tape : Fin coins → Bool) (slot : Fin (h * slots)) : List Bool :=
  let pair := finProdFinEquiv.symm slot
  sim.simulator.query (parityPointQuery n modulus (fun i => e.symm (point i)) pair.1) tape pair.2

end NPOracle.RawParityWitnessVerifierTM

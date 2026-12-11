import Theoretical.Machines.SAT.RawSATBatchModel
import Theoretical.Hierarchy.Advice.OracleAmplificationModel

namespace NPOracle.RawSATBatch

open BatchAdvice

def RawSimulator.repeat {Tape : Type} {slots : Nat} (sim : RawSimulator Tape slots) (k : Nat) :
    RawSimulator (Fin (2 * k) → Tape) ((2 * k) * slots) where
  query word tapes slot :=
    let pair := finProdFinEquiv.symm slot
    sim.query word (tapes pair.1) pair.2
  output word tapes answer :=
    decide (k < countBits (fun copy => sim.output word (tapes copy) (fun i => answer (finProdFinEquiv (copy, i)))))

def amplificationCopies (budget : Nat) : Nat := 8 * budget

end NPOracle.RawSATBatch

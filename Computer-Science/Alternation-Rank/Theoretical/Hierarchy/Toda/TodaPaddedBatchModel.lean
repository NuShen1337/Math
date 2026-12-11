import Theoretical.Hierarchy.Toda.TodaBatchModel
import Theoretical.Hierarchy.Advice.RawParityAmplifiedAdviceModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open BitOracleTime BitOracleReplace RawSATBatch BinaryResidue RawParityWitnessVerifierTM

noncomputable section

variable (A : PolynomialSATBatchDecision) (N : Nat)

def slots := A.time.eval N + 1

def width := 2 * N + 1 + A.coins.eval N + A.time.eval N * pushBound A.machine

def tape (w : List Bool) (r : Transcript (A.coins.eval N)) : Transcript (A.coins.eval w.length) :=
  if h : A.coins.eval w.length ≤ A.coins.eval N then padCoinPrefix h r else fun _ => false

def query (w : List Bool) (r : Transcript (A.coins.eval N)) (i : Fin (slots A N)) :=
  (A.batch w (tape A N w r))[i.val]?.getD []

/-- Repeated query words use the first occurrence of the answer. This
defines the response even for a mask with inconsistent duplicate entries. -/
def lookup (w : List Bool) (r : Transcript (A.coins.eval N)) (bits : Transcript (slots A N))
    (u : List Bool) : Bool :=
  let i := (A.batch w (tape A N w r)).idxOf u
  if h : i < slots A N then bits ⟨i,h⟩ else false

def simulator : RawSimulator (Transcript (A.coins.eval N)) (slots A N) where
  query := query A N
  output w r bits := A.output (lookup A N w r bits) w (tape A N w r)

def amplified (n h : Nat) :=
  ((simulator A N).repeat (amplificationCopies (parityErrorDenominator n h))).typed (width A N)

end

end NPOracle.TodaExistential.Timed.PaddedBatch

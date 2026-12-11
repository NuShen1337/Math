import Theoretical.Hierarchy.Advice.PrefixLoopModel
import Theoretical.Machines.BitOracle.BitOracleSequenceModel

namespace NPOracle.PrefixSearch

open BitOracleTime BitQuerySubstitution RawSATBatch SATQueryCertificate

/-- Given the original word and fresh coins in the usual input frame,
output a length-prefixed pair of the word and the proposed certificate.
The pair is suitable for an exact second machine to check. -/
def Finds (R : Task) (M : Machine) (coins time : Polynomial Nat) : Prop :=
  BitOracleSequence.Separate M ∧ ∀ w : List Bool, ∃ c : Transcript (coins.eval w.length) → List Bool,
    (∀ t, BitOracleSequence.Clean M answerBit (beforeInput w t) (frame (frame w (c t)) []) (time.eval w.length)) ∧
    (∀ t, (c t).length = R.width w) ∧
    3 * eventCount (Transcript (coins.eval w.length)) (fun t => R.check w (c t) ≠ true) ≤
      Fintype.card (Transcript (coins.eval w.length))

end NPOracle.PrefixSearch

import Theoretical.Machines.BitOracle.BitQuerySubstitutionModel
import Theoretical.Hierarchy.Advice.PolynomialSATBatchDecisionModel

namespace NPOracle.BitQuerySubstitution

open Turing BitOracleTime BitOracleReplace

/-- The subroutine restores its starting register and all scratch stacks.
Its sole oracle call is the prescribed translation of the input word. -/
def TracedAnswers (B : Source) (oracle : List Bool → Bool)
    (translate : List Bool → List Bool) (q : Polynomial Nat) : Prop :=
  ∀ raw, TraceWithin (B.step oracle) B.queryAt
    (initList B.base (raw.map B.inputAlphabet.symm))
    (haltList B.base [B.outputAlphabet.symm (oracle (translate raw))])
    (q.eval raw.length) [translate raw]

def TracedReturns (M : Source) (O : List Bool → Bool) (raw out : List Bool)
    (time : Nat) (calls : List (List Bool)) :=
  ∃ c, TraceWithin (M.step O) M.queryAt (BitOracleReplay.initial M raw) c time calls ∧
    c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = out

end NPOracle.BitQuerySubstitution

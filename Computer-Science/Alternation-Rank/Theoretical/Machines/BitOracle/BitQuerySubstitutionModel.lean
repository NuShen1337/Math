import Theoretical.Machines.BitOracle.BitOracleReplaceTimeModel
import Theoretical.Machines.BitOracle.BitOracleReplayModel

namespace NPOracle.BitQuerySubstitution

open Turing StateTransition Polynomial BitOracleTime BitOracleReplace

/-- A Boolean oracle subroutine that returns one bit and restores its
finite control and work stacks. It can be invoked again without a reset. -/
def Answers (B : Source) (oracle : List Bool → Bool) (language : List Bool → Prop) (q : Polynomial Nat) :=
  ∀ raw, Nonempty (EvalsToInTime (B.step oracle)
    (initList B.base (raw.map B.inputAlphabet.symm))
    (some (haltList B.base [B.outputAlphabet.symm (characteristic language raw)]))
    (q.eval raw.length))

/-- Share the stack layout and the copy phases of string-valued substitution.
The actual oracle instruction below receives one Boolean reply. -/
abbrev layout (B : Source) : Query where
  toFinTM2 := B.base
  inputAlphabet := B.inputAlphabet
  outputAlphabet := B.outputAlphabet
  queryStack := B.queryStack
  queryAlphabet := B.queryAlphabet
  replyStack := B.base.k₁
  replyAlphabet := B.outputAlphabet
  calls := B.calls
  resume _ := .halt

abbrev substitute (M B : Source) : Source where
  base := (machine M (layout B)).toFinTM2
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  queryStack := .inr (some B.queryStack)
  queryAlphabet := B.queryAlphabet
  calls := calls (layout B)
  resume l bit := match l with
    | .query u r v => StackPhaseLink.code (queryPhase M (layout B) u r) (B.resume v bit)
    | _ => .halt

def Returns (M : Source) (O : List Bool → Bool) (raw out : List Bool) (time : Nat) :=
  ∃ c : M.base.Cfg, Nonempty (EvalsToInTime (M.step O) (BitOracleReplay.initial M raw) (some c) time) ∧
    c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = out

def RandomizedWith (language target : List Bool → Prop) : Prop :=
  ∃ (M : Source) (coins time : Polynomial Nat), ∀ word : List Bool,
    ∃ output : Transcript (coins.eval word.length) → Bool,
      (∀ tape, Returns M (characteristic language) (RawSATBatch.beforeInput word tape) [output tape]
        (time.eval word.length)) ∧
      3 * eventCount (Transcript (coins.eval word.length))
        (fun tape => output tape ≠ characteristic target word) ≤ Fintype.card (Transcript (coins.eval word.length))

end NPOracle.BitQuerySubstitution

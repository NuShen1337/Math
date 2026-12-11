import Theoretical.Machines.BitOracle.BitValueOracleTimeModel
import Theoretical.Machines.BitOracle.BitMachineComposeModel

namespace NPOracle.BitValueOraclePrecompose

open Turing StateTransition BitMachineCompose

abbrev Slot (A : FinTM2) (B : BitValueOracleTime.Machine) := BitMachineCompose.Slot A B.toFinTM2

def calls (B : BitValueOracleTime.Machine) {L : Type} : Label L B.Λ → Bool
  | .second l => B.calls l
  | _ => false

def resume (A : FinTM2) (B : BitValueOracleTime.Machine) : Label A.Λ B.Λ → Code A B.toFinTM2
  | .second l => StackPhaseLink.code (secondPhase A B.toFinTM2) (B.resume l)
  | _ => .halt

/-- Run an ordinary finite transducer and then a value-oracle machine,
encoding their finite intermediate tape alphabets through raw bits. -/
abbrev machine (A : FinTM2) (input : A.Γ A.k₀ ≃ Bool) (output : A.Γ A.k₁ ≃ Bool)
    (B : BitValueOracleTime.Machine) : BitValueOracleTime.Machine where
  toFinTM2 := BitMachineCompose.machine A B.toFinTM2 output B.inputAlphabet
  inputAlphabet := input
  outputAlphabet := B.outputAlphabet
  queryStack := .inr (some B.queryStack)
  queryAlphabet := B.queryAlphabet
  replyStack := .inr (some B.replyStack)
  replyAlphabet := B.replyAlphabet
  calls := calls B
  resume := resume A B

end NPOracle.BitValueOraclePrecompose

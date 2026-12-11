import Theoretical.Machines.BitOracle.BitMachineComposeModel
import Theoretical.Machines.BitOracle.BitOracleTimeModel

namespace NPOracle.BitOraclePrecompose

open Turing BitMachineCompose

def calls (back : BitOracleTime.Machine) {L : Type} : Label L back.base.Λ → Bool
  | .second label => back.calls label
  | _ => false

def resume (front : FinTM2) (back : BitOracleTime.Machine) :
    Label front.Λ back.base.Λ → Bool → Code front back.base
  | .second label, reply => StackPhaseLink.code (secondPhase front back.base) (back.resume label reply)
  | _, _ => .halt

/-- A cleaned Boolean transducer followed by an oracle machine. The second
phase owns the query tape and carries out each of its original oracle calls. -/
def machine (front : FinTM2) (input : front.Γ front.k₀ ≃ Bool)
    (output : front.Γ front.k₁ ≃ Bool) (back : BitOracleTime.Machine) : BitOracleTime.Machine where
  base := BitMachineCompose.machine front back.base output back.inputAlphabet
  inputAlphabet := input
  outputAlphabet := back.outputAlphabet
  queryStack := .inr (some back.queryStack)
  queryAlphabet := back.queryAlphabet
  calls := calls back
  resume := resume front back

end NPOracle.BitOraclePrecompose

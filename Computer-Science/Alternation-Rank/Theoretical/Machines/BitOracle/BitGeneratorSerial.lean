import Theoretical.Machines.SAT.RawSATBatchTimedReply
import Theoretical.Machines.BitOracle.BitOracleAppendInputHandoff

namespace NPOracle.BitGeneratorSerial

open Turing RawSATBatch

private noncomputable def program (a b : SATQueryCertificate.Generator) :=
  BitMachineCompose.polynomialComposition (timedGenerator a) (timedGenerator b)

/-- Run two certified bit-string generators in order. The first output
is physically transferred to the second's input. -/
noncomputable def compose (a b : SATQueryCertificate.Generator) : SATQueryCertificate.Generator where
  machine := (program a b).tm
  inputBool := a.inputBool
  outputBool := b.outputBool
  generate bits := b.generate (a.generate bits)
  clock := (program a b).time
  runs bits := by
    have actual := (program a b).outputsFun bits
    let out := b.generate (a.generate bits)
    let time := (program a b).time.eval bits.length
    change TM2OutputsInTime (program a b).tm (bits.map (Equiv.cast a.inputBool).symm)
      (some (out.map (Equiv.cast b.outputBool).symm)) time at actual
    have input := BitOracleAppendInput.map_asTape a.inputBool bits
    have output := BitOracleAppendInput.map_asTape b.outputBool out
    have eq := congrArg₂ (fun (src : List (a.machine.Γ a.machine.k₀)) (dst : List (b.machine.Γ b.machine.k₁)) =>
      TM2OutputsInTime (program a b).tm src (some dst) time) input output
    exact ⟨Eq.mp eq actual⟩

end NPOracle.BitGeneratorSerial

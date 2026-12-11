import Theoretical.Compiler.CompilerSignedPayloadCommonResources
import Theoretical.Probability.FiniteVariation

set_option backward.isDefEq.respectTransparency false

/-!
# Reading the actual common extraction run

These observers read the real TM2 output stack after the certified transition
clock. Their fallback is proved unreachable for every ordinary input. The
observer has no descriptor argument: one physical machine works for every
public descriptor, including arbitrary joint laws of descriptor/tape/witness.
-/
noncomputable section
namespace NuSeal.CompilerSignedPayload
open Compiler NandArithmetic Turing FiniteRealLaw

def commonRunOutput {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (tape : CompiledPublicData.Tape g N) (ω : CompiledPublicData.Witness g N) :
    Option (List Bool) :=
  (NandTM2Framing.run (NandTM2Framing.header (compiledInputLength g N))
    (NandTM2Framing.suffix (commonExtractionCircuit g N))
    (NandTM2Framing.totalClock (commonExtractionCircuit g N))
    (initList (NandTM2Framing.circuitMachine (commonExtractionCircuit g N))
      (List.ofFn (Fin.append tape ω)))).map (fun st => st.stk .output)

theorem commonRunOutput_eq {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (ω : CompiledPublicData.Witness g N) :
    commonRunOutput g N tape ω = some (List.ofFn (CompiledPublicData.extract g N code tape ω)) := by
  unfold commonRunOutput
  rw [NandTM2Framing.circuit_run, commonExtractionCircuit_eval g N code]
  rfl

/-- Actual run observer, with a default that the trace theorem rules out. -/
def commonMachineOutput {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (tape : CompiledPublicData.Tape g N) (ω : CompiledPublicData.Witness g N) : Fin a → Bool :=
  ((commonRunOutput g N tape ω).bind (NandTM2.vectorDecode a)).getD (fun _ => false)

/-- The output-reader API can replace the original extraction leaf directly.
No caller-supplied correctness premise is needed. -/
theorem commonMachineOutput_eq_extract {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (ω : CompiledPublicData.Witness g N) :
    commonMachineOutput g N tape ω = CompiledPublicData.extract g N code tape ω := by
  unfold commonMachineOutput
  rw [commonRunOutput_eq g N code]
  change (NandTM2.vectorDecode a (List.ofFn (CompiledPublicData.extract g N code tape ω))).getD
    (fun _ => false) = _
  rw [NandTM2.vectorDecode_ofFn]
  rfl

/-- The actual trace observer has exactly the original law even when the public
descriptor, compiler tape and witness are jointly random and correlated. -/
theorem commonMachineOutput_jointLaw {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (μ : FiniteRealLaw ((Fin s → Bool) × CompiledPublicData.Tape g N × CompiledPublicData.Witness g N)) :
    μ.map (fun z => commonMachineOutput g N z.2.1 z.2.2) =
      μ.map (fun z => CompiledPublicData.extract g N z.1 z.2.1 z.2.2) := by
  exact congrArg μ.map (funext (fun z =>
    commonMachineOutput_eq_extract g N z.1 z.2.1 z.2.2))

end NuSeal.CompilerSignedPayload

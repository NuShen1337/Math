import Theoretical.Recovery.FinalRecoveryCircuitResources
import Theoretical.Probability.FiniteVariation

/-! # Actual ordinary-input final-recovery run and its joint output law

The machine physically reads the original tape/witness and the dynamic mask
and source descriptor. Every emitted candidate bit and its checked flag comes
from the combined NAND graph. Program/header writes and finite callback tables
are included in the measured clock and control bound.
-/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.FinalRecoveryTM2
open Compiler CompilerSignedPayload FinalRecoveryCircuit NandArithmetic Turing FiniteRealLaw
attribute [local irreducible] recoveryCircuit commonExtractionCircuit SourceCircuitCompiler.commonCircuit

variable {s m r d t B : Nat}
  (g : EvaluatorGraph s (SourceEncoding.bitLength r d B) m) (N : Nat)

/-- Observe the actual stopped output stack, without preformatting intermediate data. -/
def stoppedOutput (x : Fin (inputLength g N (sourceDescriptionLength r d t B)) → Bool) :
    Option (List Bool) :=
  let c := recoveryCircuit (t := t) g N
  (NandTM2Framing.run (NandTM2Framing.header (inputLength g N (sourceDescriptionLength r d t B)))
    (NandTM2Framing.suffix c) (NandTM2Framing.totalClock c)
    (initList (NandTM2Framing.circuitMachine c) (List.ofFn x))).map (fun st => st.stk .output)

theorem stoppedOutput_eq (x : Fin (inputLength g N (sourceDescriptionLength r d t B)) → Bool) :
    stoppedOutput (t := t) g N x = some (List.ofFn ((recoveryCircuit (t := t) g N).eval x)) := by
  dsimp only [stoppedOutput]
  rw [NandTM2Framing.circuit_run]
  rfl

/-- The unreachable default is discharged for every unrestricted input vector. -/
def machineOutput (x : Fin (inputLength g N (sourceDescriptionLength r d t B)) → Bool) :
    Fin (SourceEncoding.bitLength r d B + 1) → Bool :=
  ((stoppedOutput (t := t) g N x).bind
    (NandTM2.vectorDecode (SourceEncoding.bitLength r d B + 1))).getD (fun _ => false)

theorem machineOutput_eq (x : Fin (inputLength g N (sourceDescriptionLength r d t B)) → Bool) :
    machineOutput (t := t) g N x = (recoveryCircuit (t := t) g N).eval x := by
  unfold machineOutput
  rw [stoppedOutput_eq]
  change (NandTM2.vectorDecode _ (List.ofFn ((recoveryCircuit (t := t) g N).eval x))).getD
    (fun _ => false) = _
  rw [NandTM2.vectorDecode_ofFn]
  rfl

/-- Paid real TM2 execution, with one dimension-only clock for all ordinary inputs. -/
def outputsInTime (x : Fin (inputLength g N (sourceDescriptionLength r d t B)) → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (recoveryCircuit (t := t) g N))
      (List.ofFn x) (some (List.ofFn (machineOutput (t := t) g N x)))
      (clockBound (compiledInputLength g N) r d t B) where
  steps := NandTM2Framing.totalClock (recoveryCircuit (t := t) g N)
  evals_in_steps := by rw [machineOutput_eq]; exact NandTM2Framing.circuit_run _ _
  steps_le_m := (recoveryCircuit_resources g N).2.2.2

end NuSeal.FinalRecoveryTM2

namespace NuSeal.FinalRecoveryTM2
open Compiler CompilerSignedPayload FinalRecoveryCircuit NandArithmetic SourceEncoding
open SourceCircuitSemantics FiniteRealLaw

variable {N : Nat} (hN : 16 ≤ N) {s m : Nat}
  (g : EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)

abbrev OriginalTrial := (Fin s → Bool) × CompiledPublicData.Tape g N ×
  CompiledPublicData.Witness g N × BinaryWord (SourcePaddingCircuit.originalLength N hN) ×
    SourcePaddingCircuit.originalInstance N

/-- The data assembled here is only the actual external input, never extraction
or decoding results. The source checker descriptor is ordinary public data. -/
def originalInput (trial : OriginalTrial hN g) :=
  inputBits g N _ trial.2.1 trial.2.2.1 (fun i => bitToBool (trial.2.2.2.1 i))
    (sourceDescription (d := 256) (generatedSourceParameters N hN).radius
      (generatedSourceParameters N hN).scale (SourcePaddingCircuit.matrix trial.2.2.2.2))

def originalResult (trial : OriginalTrial hN g) : Fin (SourcePaddingCircuit.originalLength N hN + 1) → Bool :=
  let u := CompiledSourceRecovery.extract g N trial.1 trial.2.1 trial.2.2.1 + trial.2.2.2.1
  Fin.append (fun i => bitToBool (u i)) (fun _ : Fin 1 =>
    finalSourceCheck (z := (generatedSourceParameters N hN).width - 2*N^2)
      (generatedSourceParameters N hN) (SourcePaddingCircuit.matrix trial.2.2.2.2)
      (decode (generatedSourceParameters N hN).radius u))

theorem machineOutput_original (trial : OriginalTrial hN g) :
    machineOutput (r := N ^ 2) (d := 256) (t := N ^ 2) g N (originalInput hN g trial) =
      originalResult hN g trial := by
  rw [machineOutput_eq]
  exact recoveryCircuit_original_eval N hN g trial.1 trial.2.1 trial.2.2.1 trial.2.2.2.1
    (SourcePaddingCircuit.matrix trial.2.2.2.2) (SourcePaddingCircuit.matrix_binary _)

/-- Exact output law for arbitrary correlated code/tape/witness/mask/source data. -/
theorem machineOutput_jointLaw (μ : FiniteRealLaw (OriginalTrial hN g)) :
    μ.map (fun trial => machineOutput (r := N ^ 2) (d := 256) (t := N ^ 2) g N
      (originalInput hN g trial)) = μ.map (originalResult hN g) := by
  exact congrArg μ.map (funext (machineOutput_original hN g))

/-- Every event of the literal stopped stack has exactly the original law.
This avoids incorrectly imposing a Fintype instance on arbitrary lists. -/
theorem stoppedOutput_jointLaw (μ : FiniteRealLaw (OriginalTrial hN g))
    (event : Option (List Bool) → Prop) :
    μ.prob (fun trial => event (stoppedOutput (r := N ^ 2) (d := 256) (t := N ^ 2) g N
      (originalInput hN g trial))) =
      μ.prob (fun trial => event (some (List.ofFn (originalResult hN g trial)))) := by
  apply congrArg μ.prob
  funext trial
  rw [stoppedOutput_eq, ← machineOutput_eq, machineOutput_original]

end NuSeal.FinalRecoveryTM2

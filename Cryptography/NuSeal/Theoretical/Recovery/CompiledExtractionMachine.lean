import Theoretical.Compiler.CompilerSignedPayloadCommonRun
import Theoretical.Transfer.ConcretePublicModel

/-!
# Common extractor stopped output in the original source-recovery interface

The Boolean output is read from one descriptor-independent actual TM2. Here
its per-bit source encoding is identified with the original source extractor.
The source word is just notation for the same emitted bits, not a new oracle.
-/
noncomputable section
namespace NuSeal.CompiledExtractionMachine
open Compiler CompilerSignedPayload

variable {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)

/-- Per-bit source notation for the actual stopped Boolean vector. -/
def sourceExtract (tape : CompiledPublicData.Tape g N)
    (w : CompiledPublicData.Witness g N) : BinaryWord a :=
  fun i => SourceEncoding.boolToBit (commonMachineOutput g N tape w i)

theorem sourceExtract_eq (code : CompiledPublicData.Code s)
    (tape : CompiledPublicData.Tape g N) (w : CompiledPublicData.Witness g N) :
    sourceExtract g N tape w = CompiledSourceRecovery.extract g N code tape w := by
  unfold sourceExtract CompiledSourceRecovery.extract
  rw [commonMachineOutput_eq_extract g N code]

theorem publicExtract_eq {Extra : Type*} (code : CompiledPublicData.Code s)
    (data : ConcretePublicModel.Data g N Extra) (w : CompiledPublicData.Witness g N) :
    sourceExtract g N data.1 w = ConcretePublicModel.extract g N code data w :=
  sourceExtract_eq g N code data.1 w

/-- The original all-answer guarantee now refers to actual stopped bits. -/
theorem every_answer (code : CompiledPublicData.Code s)
    (tape : CompiledPublicData.Tape g N) (w : CompiledPublicData.Witness g N)
    (hw : CompiledPublicData.verify g N code tape w = true) :
    g.eval code (commonMachineOutput g N tape w) = true := by
  rw [commonMachineOutput_eq_extract g N code]
  exact CompiledPublicData.every_answer g N code tape w hw

end NuSeal.CompiledExtractionMachine

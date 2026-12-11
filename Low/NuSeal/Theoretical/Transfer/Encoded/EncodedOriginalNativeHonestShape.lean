import Theoretical.Transfer.Encoded.EncodedOriginalNativeGCEvaluator
import Theoretical.Encryption.Encoded.EncodedOriginalInstantiatedConfiguration

/-! Honest source, garbling and evaluation algorithms for the already selected
native configuration. This record contains actual program data, not correctness
fields. The whole record is transported to the original source dimensions. -/
set_option maxHeartbeats 100000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalNativeHonestData
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalQuantumPrograms EncodedOriginalNativeIOBounds EncodedOriginalNativeRoles
open EncodedOriginalNativeEvaluator EncodedOriginalInstantiatedConfiguration

/-- A dependent tuple keeps all actual algorithm data together without
normalizing the large generated dimensions when forming record projections. -/
def Data (s m N r k fg codeWidth a capacity : Nat) :=
  (graph : Compiler.EvaluatorGraph s a m) ×
    ClassicalOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s ×
    ClassicalOracleBackend.Primitive (descriptorWidth graph N r k fg) codeWidth ×
    ClassicalOracleBackend.Primitive
      (codeWidth+ConcreteKEExtraction.arity graph N (payloadWidth graph N)*(1+r)) 3

namespace Data
variable {s m N r k fg codeWidth a capacity : Nat}

def graph (data : Data s m N r k fg codeWidth a capacity) : Compiler.EvaluatorGraph s a m := data.1

def source (data : Data s m N r k fg codeWidth a capacity) :
    ClassicalOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s := data.2.1

def gcIO (data : Data s m N r k fg codeWidth a capacity) :
    ClassicalOracleBackend.Primitive (descriptorWidth data.graph N r k fg) codeWidth := data.2.2.1

def evaluation (data : Data s m N r k fg codeWidth a capacity) :
    ClassicalOracleBackend.Primitive
      (codeWidth+ConcreteKEExtraction.arity data.graph N (payloadWidth data.graph N)*(1+r)) 3 := data.2.2.2

def execute (data : Data s m N r k fg codeWidth a capacity)
    (code : Bits codeWidth)
    (raw : GarblingCircuit.Raw (ConcreteKEExtraction.arity data.graph N (payloadWidth data.graph N)) r) :
    Option (Option Bool) :=
  EncodedOriginalNativeGCEvaluator.decodeBits
    (data.evaluation.run (Fin.append code raw) (fun _ => false))

def Correct (data : Data s m N r k fg codeWidth a capacity) : Prop :=
  SourceIOCorrect (SourcePaddingCircuit.run (ell := a) (gates := capacity))
    (fun code => data.source.law code.serialize.bits) (CompiledSourceRecovery.execute data.graph) ∧
  Garbling.IOPrimitiveCorrect GarblingCircuit.runOption
    (fun code : ConcreteKEExtraction.GCExecutable data.graph N (payloadWidth data.graph N) r k fg =>
      data.gcIO.law (GarblingCircuit.description code)) data.execute

def EvaluationExact (data : Data s m N r k fg codeWidth a capacity) : Prop :=
  ∀ code raw, (data.evaluation.law (Fin.append code raw)).map EncodedOriginalNativeGCEvaluator.decodeBits =
    pure (data.execute code raw)

def toOriginal (data : Data s m N r k fg codeWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN) :
    Data s m N r k fg codeWidth (SourcePaddingCircuit.originalLength N hN)
      (SourcePaddingCircuit.originalCapacity N hN) := hc ▸ ha ▸ data

theorem toOriginal_correct (data : Data s m N r k fg codeWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN) (h : data.Correct) :
    (data.toOriginal hN ha hc).Correct := by
  subst a
  subst capacity
  exact h

theorem toOriginal_evaluationExact (data : Data s m N r k fg codeWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN) (h : data.EvaluationExact) :
    (data.toOriginal hN ha hc).EvaluationExact := by
  subst a
  subst capacity
  exact h

theorem toOriginal_evaluationResource (data : Data s m N r k fg codeWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN) :
    ClassicalOracleBackend.measuredResource (data.toOriginal hN ha hc).evaluation =
      ClassicalOracleBackend.measuredResource data.evaluation := by
  subst a
  subst capacity
  rfl

end Data


end NuSeal.EncodedOriginalNativeHonestData

#print axioms NuSeal.EncodedOriginalNativeHonestData.Data
#print axioms NuSeal.EncodedOriginalNativeHonestData.Data.execute
#print axioms NuSeal.EncodedOriginalNativeHonestData.Data.Correct
#print axioms NuSeal.EncodedOriginalNativeHonestData.Data.EvaluationExact
#print axioms NuSeal.EncodedOriginalNativeHonestData.Data.toOriginal
#print axioms NuSeal.EncodedOriginalNativeHonestData.Data.toOriginal_correct
#print axioms NuSeal.EncodedOriginalNativeHonestData.Data.toOriginal_evaluationExact
#print axioms NuSeal.EncodedOriginalNativeHonestData.Data.toOriginal_evaluationResource

#print axioms NuSeal.EncodedOriginalNativeHonestData.Data.graph
#print axioms NuSeal.EncodedOriginalNativeHonestData.Data.source
#print axioms NuSeal.EncodedOriginalNativeHonestData.Data.gcIO
#print axioms NuSeal.EncodedOriginalNativeHonestData.Data.evaluation

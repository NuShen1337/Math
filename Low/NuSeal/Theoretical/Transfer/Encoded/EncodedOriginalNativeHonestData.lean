import Theoretical.Transfer.Encoded.EncodedOriginalNativeHonestShape

/-! Actual honest algorithms for the same fixed source/GC native configuration.
Their complete functionality follows from one native perfect evaluator. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalNativeHonestData
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalQuantumPrograms EncodedOriginalNativeIOBounds EncodedOriginalNativeRoles
open EncodedOriginalNativeEvaluator EncodedOriginalInstantiatedConfiguration

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

def honestData (N : Nat) :
    Data (nativeCodeWidth ((configuration obfuscate hObfuscate evaluator ot).sourceRole N))
      (evaluator.sourceWires (configuration obfuscate hObfuscate evaluator ot).sourceRole
        (configuration obfuscate hObfuscate evaluator ot).sourceInputFits N)
      N (ot.receiverTape (otRole N)) (ot.keyWidth (otRole N))
      (ot.programs (otRole N)).firstCircuit.gates
      (nativeCodeWidth ((configuration obfuscate hObfuscate evaluator ot).gcRole N))
      (SourceProgramSerialization.sourceFamilyLength N) (SourceProgramSerialization.sourceFamilyCapacity N) :=
  ⟨EncodedOriginalInstantiatedConfiguration.graph obfuscate hObfuscate evaluator ot N,
   EncodedOriginalNativeMain.sourceAlgorithms (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole
    (configuration obfuscate hObfuscate evaluator ot).sourceInputFits
    (configuration obfuscate hObfuscate evaluator ot).sourceGateFits N,
   EncodedOriginalNativeMain.gcAlgorithms ot (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole otRole
    (configuration obfuscate hObfuscate evaluator ot).gcRole
    (EncodedOriginalInstantiatedConfiguration.graph obfuscate hObfuscate evaluator ot)
    (configuration obfuscate hObfuscate evaluator ot).gcInputFits
    (configuration obfuscate hObfuscate evaluator ot).gcGateFits N,
   EncodedOriginalNativeGCEvaluator.primitive evaluator
    ((configuration obfuscate hObfuscate evaluator ot).gcRole N)
    ((configuration obfuscate hObfuscate evaluator ot).gcInputFits N)⟩

theorem honestData_execute_eq (N : Nat) :
    (honestData obfuscate hObfuscate evaluator ot N).execute =
      EncodedOriginalNativeGCEvaluator.execute evaluator
        ((configuration obfuscate hObfuscate evaluator ot).gcRole N)
        ((configuration obfuscate hObfuscate evaluator ot).gcInputFits N) := by
  funext code raw
  exact congrArg EncodedOriginalNativeGCEvaluator.decodeBits
    (EncodedOriginalNativeGCEvaluator.primitive_run evaluator _ _ code raw (fun _ => false))

theorem honestData_correct (hPerfect : evaluator.Perfect) (N : Nat) :
    (honestData obfuscate hObfuscate evaluator ot N).Correct := by
  constructor
  · exact evaluator.source_correct
      (configuration obfuscate hObfuscate evaluator ot).sourceRole
      (configuration obfuscate hObfuscate evaluator ot).sourceInputFits
      (configuration obfuscate hObfuscate evaluator ot).sourceGateFits hPerfect N
  · rw [honestData_execute_eq]
    exact EncodedOriginalNativeGCEvaluator.gc_correct evaluator
      (configuration obfuscate hObfuscate evaluator ot).gcRole
      (fun N => EncodedSourceIOPins.originalGCSeed
        (EncodedOriginalInstantiatedConfiguration.graph obfuscate hObfuscate evaluator ot N)
        N (payloadWidth (EncodedOriginalInstantiatedConfiguration.graph obfuscate hObfuscate evaluator ot N) N)
        (ot.receiverTape (otRole N)))
      (configuration obfuscate hObfuscate evaluator ot).gcInputFits
      (configuration obfuscate hObfuscate evaluator ot).gcGateFits hPerfect N

theorem honestData_evaluationExact (N : Nat) :
    (honestData obfuscate hObfuscate evaluator ot N).EvaluationExact := by
  intro code raw
  rw [honestData_execute_eq]
  exact EncodedOriginalNativeGCEvaluator.decoded_primitive_law evaluator _ _ code raw

theorem evaluation_polynomialFamily :
    ClassicalOracleBackend.PolynomialFamily
      (fun N => (honestData obfuscate hObfuscate evaluator ot N).evaluation) :=
  EncodedOriginalNativeGCEvaluator.primitive_polynomialFamily evaluator
    (configuration obfuscate hObfuscate evaluator ot).gcRole
    (configuration obfuscate hObfuscate evaluator ot).gcPolynomial
    (configuration obfuscate hObfuscate evaluator ot).gcInputFits

def originalData (N : Nat) (hN : 16 ≤ N) :=
  (honestData obfuscate hObfuscate evaluator ot N).toOriginal hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])

theorem originalData_correct (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16 ≤ N) :
    (originalData obfuscate hObfuscate evaluator ot N hN).Correct :=
  Data.toOriginal_correct _ _ _ _ (honestData_correct obfuscate hObfuscate evaluator ot hPerfect N)

theorem originalData_evaluationExact (N : Nat) (hN : 16 ≤ N) :
    (originalData obfuscate hObfuscate evaluator ot N hN).EvaluationExact :=
  Data.toOriginal_evaluationExact _ _ _ _ (honestData_evaluationExact obfuscate hObfuscate evaluator ot N)

theorem originalData_evaluation_resources :
    ∃ bound : Monomial, ∀ N (hN : 16 ≤ N),
      ClassicalOracleBackend.measuredResource
        (originalData obfuscate hObfuscate evaluator ot N hN).evaluation ≤ bound.eval N := by
  obtain ⟨bound,hbound⟩ := evaluation_polynomialFamily obfuscate hObfuscate evaluator ot
  refine ⟨bound, fun N hN => ?_⟩
  rw [originalData, Data.toOriginal_evaluationResource]
  exact hbound N

end NuSeal.EncodedOriginalNativeHonestData

#print axioms NuSeal.EncodedOriginalNativeHonestData.honestData
#print axioms NuSeal.EncodedOriginalNativeHonestData.honestData_execute_eq
#print axioms NuSeal.EncodedOriginalNativeHonestData.honestData_correct
#print axioms NuSeal.EncodedOriginalNativeHonestData.honestData_evaluationExact
#print axioms NuSeal.EncodedOriginalNativeHonestData.evaluation_polynomialFamily
#print axioms NuSeal.EncodedOriginalNativeHonestData.originalData
#print axioms NuSeal.EncodedOriginalNativeHonestData.originalData_correct
#print axioms NuSeal.EncodedOriginalNativeHonestData.originalData_evaluationExact
#print axioms NuSeal.EncodedOriginalNativeHonestData.originalData_evaluation_resources

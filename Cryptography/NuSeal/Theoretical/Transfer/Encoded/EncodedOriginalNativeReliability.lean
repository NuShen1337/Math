import Theoretical.Transfer.Encoded.EncodedOriginalNativeHonestData
import Theoretical.Encryption.OriginalSchemeReliability

/-! Full original honest reliability for the same fixed native configuration.
The single native evaluator's perfect functionality supplies both source and
garbling correctness. The full original KeyGen is neither restricted nor
resampled, and all finite inner-noise outcomes remain in the encryption law.
No computational security premise is needed for this correctness theorem. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalNativeReliability
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeIOBounds EncodedOriginalNativeRoles EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalNativeHonestData

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

/-- The full original honest distribution with the actual framed native
source/gc algorithms and the actual same native evaluator. -/
def fullHonestLaw (N : Nat) (hN : 16 ≤ N) (b : Bool) : FiniteRealLaw (Option Bool) :=
  let data := originalData obfuscate hObfuscate evaluator ot N hN
  OriginalOuterCorrectness.fullHonestLaw N hN data.graph
    (fun code => data.source.law code.serialize.bits) (ot.ot (otRole N)) (ot.image (otRole N))
    (fun code => data.gcIO.law (GarblingCircuit.description code)) data.execute b

/-- Every supported complete honest key retains the strict original error
bound. Both source and GC functionality are derived from the one Perfect
premise, while honest outer OT correctness is already part of its native data. -/
theorem honestKey_error_lt (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16 ≤ N) :
    let data := originalData obfuscate hObfuscate evaluator ot N hN
    ∀ sample : OriginalAlgorithms.FullSample N hN data.graph (Bits (ot.receiverTape (otRole N))),
    0 < (OriginalAlgorithms.fullKeyGen N hN data.graph
      (fun code => data.source.law code.serialize.bits)).weight sample →
    ∀ b : Bool,
    (OriginalOuterCorrectness.encryptionLaw N hN data.graph (ot.ot (otRole N)) (ot.image (otRole N))
      (fun code => data.gcIO.law (GarblingCircuit.description code))
      (OriginalAlgorithms.publicProjection N hN data.graph (ot.ot (otRole N)).first sample) b).prob
      (fun ct => OriginalOuterCorrectness.honestDecrypt N hN data.graph (ot.ot (otRole N))
        data.execute sample ct ≠ some b) < ((2 : ℝ)^N)⁻¹ := by
  let data := originalData obfuscate hObfuscate evaluator ot N hN
  have hc := originalData_correct obfuscate hObfuscate evaluator ot hPerfect N hN
  dsimp only
  intro sample hs b
  exact OriginalSchemeReliability.honestKey_error_lt N hN data.graph
    (fun code => data.source.law code.serialize.bits) hc.1 (ot.ot (otRole N)) (ot.image (otRole N))
    (fun code => data.gcIO.law (GarblingCircuit.description code)) data.execute hc.2 sample hs b

/-- Finite-parameter full-scheme correctness from native perfect iO evaluation
and honest OT correctness alone. No local hSource, hGC or law identity is an
additional argument. The source/compiler/M/OT tapes are the whole original law. -/
theorem fullHonestLaw_error_lt (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16 ≤ N) (b : Bool) :
    (fullHonestLaw obfuscate hObfuscate evaluator ot N hN b).prob
      (fun result => result ≠ some b) < ((2 : ℝ)^N)⁻¹ := by
  let data := originalData obfuscate hObfuscate evaluator ot N hN
  have hc := originalData_correct obfuscate hObfuscate evaluator ot hPerfect N hN
  exact OriginalSchemeReliability.fullHonestLaw_error_lt N hN data.graph
    (fun code => data.source.law code.serialize.bits) hc.1 (ot.ot (otRole N)) (ot.image (otRole N))
    (fun code => data.gcIO.law (GarblingCircuit.description code)) data.execute hc.2 b

/-- The same emitted three-bit evaluator has a complete polynomial classical
machine bound alongside full honest correctness; its decoded law was proved
in originalData_evaluationExact for every raw code and raw label word. -/
theorem fullHonestLaw_error_and_evaluation_resources (hPerfect : evaluator.Perfect) :
    ∃ bound : Monomial, ∀ N (hN : 16 ≤ N),
      ClassicalOracleBackend.measuredResource
        (originalData obfuscate hObfuscate evaluator ot N hN).evaluation ≤ bound.eval N ∧
      ∀ b : Bool, (fullHonestLaw obfuscate hObfuscate evaluator ot N hN b).prob
        (fun result => result ≠ some b) < ((2 : ℝ)^N)⁻¹ := by
  obtain ⟨bound,hbound⟩ := originalData_evaluation_resources obfuscate hObfuscate evaluator ot
  exact ⟨bound, fun N hN => ⟨hbound N hN,
    fun b => fullHonestLaw_error_lt obfuscate hObfuscate evaluator ot hPerfect N hN b⟩⟩

end NuSeal.EncodedOriginalNativeReliability

#print axioms NuSeal.EncodedOriginalNativeReliability.fullHonestLaw
#print axioms NuSeal.EncodedOriginalNativeReliability.honestKey_error_lt
#print axioms NuSeal.EncodedOriginalNativeReliability.fullHonestLaw_error_lt
#print axioms NuSeal.EncodedOriginalNativeReliability.fullHonestLaw_error_and_evaluation_resources

import Theoretical.CCA2.Source.NativeCCASourceRecovery

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/-! The existing native classical iO/strong OT assumptions supply all six
primitive comparisons for the actual response-containing recovery record.
Source functionality comes from the same native Perfect evaluator.
-/
namespace NuSeal.NativeCCA.SourceFamily
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalQuantumPrograms
open EncodedClassicalOriginalNativeTransport

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
  {ell contextWidth stateWidth : Nat → Nat}
  (source0 : ∀ N, SamplingTwoStage.First (encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (source1 : ∀ N, SamplingTwoStage.Second (encryption obfuscate hObfuscate evaluator ot N) (ell N) N
    (publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (coordinate : ∀ N, Fin (ell N))
  (hOT : EncodedClassicalOriginalNativeOTSecurity.NativeSecurity ot otRole otRole)
  (hsourceSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hgcSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).gcRole)
  (hPerfect : evaluator.Perfect)

include hOT hsourceSecurity hgcSecurity hPerfect in
theorem primitive_security (bound : Monomial) :
    ∃ os orr iss irr gc src : Nat → ℝ,
    Negligible os ∧ Negligible orr ∧ Negligible iss ∧ Negligible irr ∧ Negligible gc ∧ Negligible src ∧
    ∀ N (hN : 16 ≤ N), ActualRoleLegalIndex N →
    EncodedClassicalOriginalConditionalMain.PrimitiveSecurity hN
      (recoveryData obfuscate hObfuscate evaluator ot source0 source1 coordinate N hN)
      (ot.image (otRole N)) bound (os N) (orr N) (iss N) (irr N) (gc N) (src N) := by
  let io := IOFamily.standard obfuscate hObfuscate
  let cfg := configuration obfuscate hObfuscate evaluator ot
  let g := graph obfuscate hObfuscate evaluator ot
  let prog := programs obfuscate hObfuscate evaluator ot source0 source1 coordinate
  let srcProg := EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot
  obtain ⟨os,orr,iss,irr,hos,hor,hiss,hirr,hot⟩ := hOT.originalRole_bounds bound 0
    (fun N _ _ => ⟨le_rfl,le_rfl⟩)
  obtain ⟨src,hsrc,hsrcBound⟩ := EncodedClassicalOriginalNativeIOBounds.source_security io cfg.sourceRole
    SourceProgramSerialization.sourceFamilySeed cfg.sourceInputFits cfg.sourceGateFits bound 0
    (fun N _ _ => (roles_lower obfuscate hObfuscate evaluator ot N).1) hsourceSecurity
  obtain ⟨gc,hgc,hgcBound⟩ := EncodedClassicalOriginalNativeIOBounds.gc_security io cfg.gcRole
    (a := fun N => ConcreteKEExtraction.arity (g N) N (payloadWidth (g N) N))
    (r := fun N => ot.receiverTape (otRole N)) (k := fun N => ot.keyWidth (otRole N))
    (fg := fun N => (ot.programs (otRole N)).firstCircuit.gates)
    (cg := fun N => ConcreteKEExtraction.cap (g N) N (payloadWidth (g N) N))
    (fun N => EncodedSourceIOPins.originalGCSeed (g N) N (payloadWidth (g N) N) (ot.receiverTape (otRole N)))
    cfg.gcInputFits cfg.gcGateFits bound 0
    (fun N _ _ => (roles_lower obfuscate hObfuscate evaluator ot N).2.2.2) hgcSecurity
  refine ⟨os,orr,iss,irr,gc,src,hos,hor,hiss,hirr,hgc,hsrc,fun N hN hlegal => ?_⟩
  let data := EncodedOriginalPrimitiveAdmissions.ReceiverInstance.mk (g N) (prog N).toQuantum
    (QuantumOracleBackend.fromClassical (srcProg N)) (ot.correct (otRole N))
  apply toOriginal_security data hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength,dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity,dite_eq_left hN])
    (ot.image (otRole N)) bound (os N) (orr N) (iss N) (irr N) (gc N) (src N)
  obtain ⟨hOS,hOR,hIS,hIR⟩ := hot N hlegal (Nat.zero_le N)
  constructor
  · exact hOS
  · exact hOR
  · exact hIS
  · exact hIR
  · simpa only [data,prog,programs,EncodedINDClassicalNative.Family.programs,
      EncodedClassicalOriginalNativeMain.programs,EncodedClassicalOriginalNativeMain.gcAlgorithms,
      EncodedClassicalOriginalPrograms.Programs.toQuantum,EncodedClassicalOriginalPrograms.Programs.toCrypto,
      EncodedOriginalClassicalCrypto.Programs.toQuantum,QuantumOracleBackend.fromClassical_law]
      using hgcBound N hlegal (Nat.zero_le N)
  · simpa only [data,srcProg,EncodedINDClassicalNative.Family.source,
      EncodedClassicalOriginalNativeMain.sourceAlgorithms,QuantumOracleBackend.fromClassical_law]
      using hsrcBound N hlegal (Nat.zero_le N)
  · have hcorrect := (EncodedOriginalNativeHonestData.honestData_correct obfuscate hObfuscate evaluator ot hPerfect N).1
    simpa only [data,srcProg,EncodedINDClassicalNative.Family.source,
      EncodedClassicalOriginalNativeMain.sourceAlgorithms,QuantumOracleBackend.fromClassical_law,
      g,EncodedOriginalNativeHonestData.honestData,EncodedOriginalNativeHonestData.Data.graph,
      EncodedOriginalNativeHonestData.Data.source,EncodedOriginalNativeMain.sourceAlgorithms] using hcorrect

end NuSeal.NativeCCA.SourceFamily

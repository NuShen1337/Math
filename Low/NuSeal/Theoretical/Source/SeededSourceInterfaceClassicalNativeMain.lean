import Theoretical.Transfer.Classical.EncodedClassicalOriginalNativeMain
import Theoretical.Source.SeededSourceInterfaceClassicalConditionalMain

/-! Thin internally seeded source-map adapter for the original classical root.
All runtime algorithms, security experiments, key widths, and success events
are imported unchanged. Only the reduction frontend sees the internal false
wire; the primitive receiver still accepts its original k-bit input, including
k = 0. Completeness and soundness apply on that seeded input only.
The original measured-resource and all-menu gate bounds remain explicit. -/
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedClassicalOriginalNativeMain
open EncodedOracleDAG FiniteRealLaw WrapperResources UniversalNand
open EncodedOriginalQuantumPrograms EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds
open EncodedOriginalPrimitiveAdmissions EncodedClassicalOriginalAdmission
open EncodedClassicalOriginalNativeOTSecurity EncodedClassicalOriginalNativeTransport


variable (ot : OTFamily) (io : IOFamily)
  (sourceRole outerRole imageRole gcRole : Nat → Nat)
  (sourceInputFits : ∀ N, SourceProgramSerialization.sourceFamilyLength N  ≤  io.nativeInputs (sourceRole N))
  (sourceGateFits : ∀ N, 3+SourceProgramSerialization.sourceFamilyCapacity N  ≤  io.nativeGates (sourceRole N))
  {m dWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (io.nativeCodeWidth (sourceRole N))
    (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (gcInputFits : ∀ N, gcInputs (g N) N (ot.receiverTape (imageRole N))  ≤  io.nativeInputs (gcRole N))
  (gcGateFits : ∀ N, 3+gcGates (g N) N (ot.keyWidth (imageRole N))
    (ot.programs (imageRole N)).firstCircuit.gates  ≤  io.nativeGates (gcRole N))

variable
  (adversary : ∀ N, ClassicalOracleBackend.Primitive
    (EncodedOriginalPayload.originalPublicWidth (g N) N (ot.keyWidth (outerRole N))) (dWidth N))
  (fresh : ∀ N, ClassicalOracleBackend.Primitive
    ((EncodedOriginalPayload.originalPublicWidth (g N) N (ot.keyWidth (outerRole N))+dWidth N)+
      payloadWidth (g N) N*cipherWidth (g N) N (ot.receiverTape (imageRole N))
        (io.nativeCodeWidth (gcRole N)) (ot.responseWidth (outerRole N))) 1)

variable
  (hsourceRole : PolynomiallyBounded sourceRole) (houterRole : PolynomiallyBounded outerRole)
  (himageRole : PolynomiallyBounded imageRole) (hgcRole : PolynomiallyBounded gcRole)
  (hm : PolynomiallyBounded m)
  (hH : ClassicalOracleBackend.PolynomialFamily adversary)
  (hfresh : ClassicalOracleBackend.PolynomialFamily fresh)
  (roleCutoff : Nat)
  (hroles : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N →
    N ≤ sourceRole N ∧ N ≤ outerRole N ∧ N ≤ imageRole N ∧ N ≤ gcRole N)
  (hOT : NativeSecurity ot outerRole imageRole)
  (hsourceSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn io sourceRole)
  (hgcSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn io gcRole)
  (sourceCorrect : ∀ N, ActualRoleLegalIndex N →
    SourceIOCorrect (SourcePaddingCircuit.run
      (ell := SourceProgramSerialization.sourceFamilyLength N)
      (gates := SourceProgramSerialization.sourceFamilyCapacity N))
      (fun code => (sourceAlgorithms io sourceRole sourceInputFits sourceGateFits N).law code.serialize.bits)
      (CompiledSourceRecovery.execute (g N)))
  (Ca da Ce de : Nat) (hCa : 0<Ca) (hCe : 0<Ce)
  (C d D cutoff Ag kg jg : Nat) (hC : 16 ≤ C) (hdMenu : 1 ≤ d) (hD : 1 ≤ D)
  (houterUpper : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N → outerRole N ≤ N^D)
  (reduce : ∀ lam i, NandArithmetic.Circuit (ot.keyWidth lam+1)
    (EncodedOTSupportMenu.actualInputWidth C d D lam i))
  (hcomplete : ∀ lam, cutoff ≤ lam → ∀ i,
    NuSeal.Exploration.ConstantSeededMenu.MapComplete (ot.image lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff ≤ lam → ∀ i,
    NuSeal.Exploration.ConstantSeededMenu.MapSound (ot.image lam).firstCircuit (reduce lam i))
  (hreduce : ∀ lam i, (reduce lam i).gates  ≤ 
    Ag*(EncodedOTSupportMenu.actualSize C d D lam i+1)^kg*(lam+1)^jg)

include hsourceRole houterRole himageRole hgcRole hm hH hfresh hroles hOT hsourceSecurity hgcSecurity
  sourceCorrect hCa hCe hC hdMenu hD houterUpper hcomplete hsound hreduce in
/-- Classical-native-security conditional main theorem. Every original and menu test is
an actual proved polynomial program; every local iO law is constructed from
the one native Obf. No gap envelope, wrapper admission, or second support OT is
an additional premise. The result is finiteness, not a finite security cutoff. -/
theorem seeded_legal_goodMass_indices_finite :
    (goodMassIndices ot io sourceRole outerRole imageRole gcRole sourceInputFits sourceGateFits
      g gcInputFits gcGateFits adversary fresh Ca da Ce de).Finite := by
  let image := fun N => ot.programs (imageRole N)
  let himage := fun N => ot.correct (imageRole N)
  let prog := programs ot io sourceRole outerRole imageRole gcRole g gcInputFits gcGateFits adversary fresh
  let source := sourceAlgorithms io sourceRole sourceInputFits sourceGateFits
  let correct := fun N => ot.correct (outerRole N)
  have hr := polynomiallyBounded_comp ot.receiverTape_poly himageRole
  have hk := polynomiallyBounded_comp ot.keyWidth_poly himageRole
  have hfg := polynomiallyBounded_comp ot.firstGates_poly himageRole
  have houterRT := polynomiallyBounded_comp ot.receiverTape_poly houterRole
  have houterST := polynomiallyBounded_comp ot.senderTape_poly houterRole
  have hkey := polynomiallyBounded_comp ot.keyWidth_poly houterRole
  have hcode := polynomiallyBounded_comp io.nativeCodeWidth_poly hgcRole
  have hresponse := polynomiallyBounded_comp ot.responseWidth_poly houterRole
  have hd : PolynomiallyBounded dWidth := polynomiallyBounded_of_le hH
    (fun N => by unfold ClassicalOracleBackend.measuredResource; omega)
  have hfirst := polynomiallyBounded_comp ot.firstGates_poly houterRole
  have hsender := polynomiallyBounded_comp ot.senderGates_poly houterRole
  have hsource := io.sourceProgram_polynomialFamily sourceRole hsourceRole
    SourceProgramSerialization.sourceFamilySeed sourceInputFits sourceGateFits
  have hgc := io.gcProgram_polynomialFamily gcRole hgcRole
    (fun N => EncodedSourceIOPins.originalGCSeed (g N) N (payloadWidth (g N) N)
      (ot.receiverTape (imageRole N))) gcInputFits gcGateFits
  have hImageResponse := polynomiallyBounded_comp ot.responseWidth_poly himageRole
  have hdecoder := polynomiallyBounded_comp ot.decoderGates_poly himageRole
  obtain ⟨supportBound,supportRho,_,hsupportRho,_,hsupportSender,hsupportDecoder,hsupportReceiver⟩ :=
    hOT.native_support
  obtain ⟨bound,hfinite⟩ := EncodedClassicalOriginalConditionalMain.seeded_legal_goodMass_indices_finite
    g image himage prog source correct hm hr hk hfg houterRT houterST hkey hcode hresponse hd
    hfirst hsender hsource hgc hH hfresh hImageResponse hdecoder Ca da Ce de hCa hCe
    C d D roleCutoff cutoff Ag kg jg hC hdMenu hD outerRole
    (fun N hlegal hlarge => ⟨(hroles N hlegal hlarge).2.1,houterUpper N hlegal hlarge⟩)
    ot.receiverTape ot.keyWidth (fun lam => (ot.programs lam).firstCircuit.gates)
    (fun lam => Bits (ot.senderTape lam)) (fun lam => Bits (ot.responseWidth lam))
    ot.image (allowedDet ot supportBound) supportRho
    (fun lam hprotected _ => hsupportSender lam hprotected) hsupportRho hsupportDecoder
    reduce hcomplete hsound ot.keyWidth_poly hreduce hsupportReceiver
  obtain ⟨os,orr,iss,irr,hos,hor,his,hir,hot⟩ := hOT.originalRole_bounds bound roleCutoff
    (fun N hlegal hlarge => ⟨(hroles N hlegal hlarge).2.1,(hroles N hlegal hlarge).2.2.1⟩)
  obtain ⟨srcGap,hsrcGap,hsrc⟩ := EncodedClassicalOriginalNativeIOBounds.source_security io sourceRole
    SourceProgramSerialization.sourceFamilySeed sourceInputFits sourceGateFits bound roleCutoff
    (fun N hlegal hlarge => (hroles N hlegal hlarge).1) hsourceSecurity
  obtain ⟨gcGap,hgcGap,hgcBound⟩ := EncodedClassicalOriginalNativeIOBounds.gc_security io gcRole
    (a := fun N => ConcreteKEExtraction.arity (g N) N (payloadWidth (g N) N))
    (r := fun N => ot.receiverTape (imageRole N)) (k := fun N => ot.keyWidth (imageRole N))
    (fg := fun N => (ot.programs (imageRole N)).firstCircuit.gates)
    (cg := fun N => ConcreteKEExtraction.cap (g N) N (payloadWidth (g N) N))
    (fun N => EncodedSourceIOPins.originalGCSeed (g N) N (payloadWidth (g N) N)
      (ot.receiverTape (imageRole N))) gcInputFits gcGateFits bound roleCutoff
    (fun N hlegal hlarge => (hroles N hlegal hlarge).2.2.2) hgcSecurity
  apply hfinite os orr iss irr gcGap srcGap hos hor his hir hgcGap hsrcGap roleCutoff
  intro N hN hlegal hlarge
  let data := ReceiverInstance.mk (g N) (prog N).toQuantum (QuantumOracleBackend.fromClassical (source N)) (correct N)
  apply toOriginal_security data hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])
    ((image N).toCircuitOT (himage N)) bound (os N) (orr N) (iss N) (irr N) (gcGap N) (srcGap N)
  obtain ⟨hOS,hOR,hIS,hIR⟩ := hot N hlegal hlarge
  constructor
  · exact hOS
  · exact hOR
  · exact hIS
  · exact hIR
  · simpa only [data,prog,programs,gcAlgorithms, EncodedClassicalOriginalPrograms.Programs.toQuantum,
      EncodedClassicalOriginalPrograms.Programs.toCrypto,
      EncodedOriginalClassicalCrypto.Programs.toQuantum, QuantumOracleBackend.fromClassical_law]
      using hgcBound N hlegal hlarge
  · simpa only [data,source,sourceAlgorithms, QuantumOracleBackend.fromClassical_law]
      using hsrc N hlegal hlarge
  · simpa only [data,source, QuantumOracleBackend.fromClassical_law] using sourceCorrect N hlegal

end NuSeal.EncodedClassicalOriginalNativeMain

#print axioms NuSeal.EncodedClassicalOriginalNativeMain.seeded_legal_goodMass_indices_finite

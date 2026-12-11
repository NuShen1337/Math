import Theoretical.Primitives.Interfaces.EncodedOriginalNativeIOBounds
import Theoretical.Primitives.Interfaces.EncodedOriginalNativeOTSecurity
import Theoretical.Transfer.Encoded.EncodedOriginalNativeTransport

/-! One native classical iO and one native strong OT instantiate the original
conditional main theorem. Source/gcIO are built by checked pin closure,
literal native framing, and the actual native algorithm; outer/image/support
OT all use the same native OT code. Functional correctness for the same source
evaluator remains an explicit perfect-iO correctness instance. Only the
matrix-only decision Karp maps and their NAND bounds remain external reduction
content. No caller supplies six gap sequences or wrapper admissions. -/
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedOriginalNativeMain
open EncodedOracleDAG FiniteRealLaw WrapperResources UniversalNand
open EncodedOriginalQuantumPrograms EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds
open EncodedOriginalPrimitiveAdmissions EncodedKEHybridAdmission
open EncodedOriginalNativeOTSecurity EncodedOriginalNativeTransport

/-- Actual full garbling input and gate dimensions, before native padding. -/
def gcInputs {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N r : Nat) : Nat :=
  ConcreteKEExtraction.arity g N (payloadWidth g N)*(1+r)

def gcGates {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N k fg : Nat) : Nat :=
  GarblingCircuit.gateCapacity (ConcreteKEExtraction.arity g N (payloadWidth g N)) k 2 fg
    (ConcreteKEExtraction.cap g N (payloadWidth g N))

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

/-- Source role and source framing fits precede the evaluator and Comp data. -/
def sourceAlgorithms := io.sourceProgram sourceRole SourceProgramSerialization.sourceFamilySeed
  sourceInputFits sourceGateFits

/-- The actual source/gc obfuscators are calls to the same native Obf. -/
def gcAlgorithms (N : Nat) : ClassicalOracleBackend.Primitive
    (descriptorWidth (g N) N (ot.receiverTape (imageRole N)) (ot.keyWidth (imageRole N))
      (ot.programs (imageRole N)).firstCircuit.gates) (io.nativeCodeWidth (gcRole N)) :=
  io.gcProgram gcRole
    (fun N => EncodedSourceIOPins.originalGCSeed (g N) N (payloadWidth (g N) N)
      (ot.receiverTape (imageRole N))) gcInputFits gcGateFits N

variable
  (adversary : ∀ N, QuantumOracleBackend.Primitive
    (EncodedOriginalPayload.originalPublicWidth (g N) N (ot.keyWidth (outerRole N))) (dWidth N))
  (fresh : ∀ N, QuantumOracleBackend.Primitive
    ((EncodedOriginalPayload.originalPublicWidth (g N) N (ot.keyWidth (outerRole N))+dWidth N)+
      payloadWidth (g N) N*cipherWidth (g N) N (ot.receiverTape (imageRole N))
        (io.nativeCodeWidth (gcRole N)) (ot.responseWidth (outerRole N))) 1)

/-- Honest roles are literal specializations; only H/fresh code is adversarial. -/
def programs (N : Nat) := ot.originalPrograms outerRole imageRole (g N)
  (gcAlgorithms ot io sourceRole imageRole gcRole g gcInputFits gcGateFits N) (adversary N) (fresh N)

/-- The exact original legal good-mass set for these concretely constructed
honest algorithms. No target-good event enters any executed program. -/
def goodMassIndices (Ca da Ce de : Nat) : Set Nat :=
  EncodedOriginalConditionalMain.goodMassIndices g
    (fun N => ot.programs (imageRole N)) (fun N => ot.correct (imageRole N))
    (programs ot io sourceRole outerRole imageRole gcRole g gcInputFits gcGateFits adversary fresh)
    (sourceAlgorithms io sourceRole sourceInputFits sourceGateFits)
    (fun N => ot.correct (outerRole N)) Ca da Ce de

variable
  (hsourceRole : PolynomiallyBounded sourceRole) (houterRole : PolynomiallyBounded outerRole)
  (himageRole : PolynomiallyBounded imageRole) (hgcRole : PolynomiallyBounded gcRole)
  (hm : PolynomiallyBounded m)
  (hH : QuantumOracleBackend.PolynomialFamily adversary)
  (hfresh : QuantumOracleBackend.PolynomialFamily fresh)
  (roleCutoff : Nat)
  (hroles : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N →
    N ≤ sourceRole N ∧ N ≤ outerRole N ∧ N ≤ imageRole N ∧ N ≤ gcRole N)
  (hOT : NativeSecurity ot outerRole imageRole)
  (hsourceSecurity : io.SecureOn sourceRole) (hgcSecurity : io.SecureOn gcRole)
  (sourceCorrect : ∀ N, ActualRoleLegalIndex N →
    SourceIOCorrect (SourcePaddingCircuit.run
      (ell := SourceProgramSerialization.sourceFamilyLength N)
      (gates := SourceProgramSerialization.sourceFamilyCapacity N))
      (fun code => (sourceAlgorithms io sourceRole sourceInputFits sourceGateFits N).law code.serialize.bits)
      (CompiledSourceRecovery.execute (g N)))
  (Ca da Ce de : Nat) (hCa : 0<Ca) (hCe : 0<Ce)
  (C d D cutoff Ag kg jg : Nat) (hC : 16 ≤ C) (hdMenu : 1 ≤ d) (hD : 1 ≤ D)
  (houterUpper : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N → outerRole N ≤ N^D)
  (reduce : ∀ lam i, NandArithmetic.Circuit (ot.keyWidth lam)
    (EncodedOTSupportMenu.actualInputWidth C d D lam i))
  (hcomplete : ∀ lam, cutoff ≤ lam → ∀ i,
    EncodedOTSupportMenu.MapComplete (ot.image lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff ≤ lam → ∀ i,
    EncodedOTSupportMenu.MapSound (ot.image lam).firstCircuit (reduce lam i))
  (hreduce : ∀ lam i, (reduce lam i).gates  ≤ 
    Ag*(EncodedOTSupportMenu.actualSize C d D lam i+1)^kg*(lam+1)^jg)

include hsourceRole houterRole himageRole hgcRole hm hH hfresh hroles hOT hsourceSecurity hgcSecurity
  sourceCorrect hCa hCe hC hdMenu hD houterUpper hcomplete hsound hreduce in
/-- Native-security conditional main theorem. Every original and menu test is
an actual proved polynomial program; every local iO law is constructed from
the one native Obf. No gap envelope, wrapper admission, or second support OT is
an additional premise. The result is finiteness, not a finite security cutoff. -/
theorem legal_goodMass_indices_finite :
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
    (fun N => (adversary N).output_le_resource)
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
  obtain ⟨bound,hfinite⟩ := EncodedOriginalConditionalMain.legal_goodMass_indices_finite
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
  obtain ⟨srcGap,hsrcGap,hsrc⟩ := io.source_security sourceRole
    SourceProgramSerialization.sourceFamilySeed sourceInputFits sourceGateFits bound roleCutoff
    (fun N hlegal hlarge => (hroles N hlegal hlarge).1) hsourceSecurity
  obtain ⟨gcGap,hgcGap,hgcBound⟩ := io.gc_security gcRole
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
  · simpa only [data,prog,programs,gcAlgorithms, EncodedOriginalNativeRoles.OTFamily.originalPrograms,
      EncodedOriginalClassicalCrypto.Programs.toQuantum, QuantumOracleBackend.fromClassical_law]
      using hgcBound N hlegal hlarge
  · simpa only [data,source,sourceAlgorithms, QuantumOracleBackend.fromClassical_law]
      using hsrc N hlegal hlarge
  · simpa only [data,source, QuantumOracleBackend.fromClassical_law] using sourceCorrect N hlegal

end NuSeal.EncodedOriginalNativeMain

#print axioms NuSeal.EncodedOriginalNativeMain.gcInputs
#print axioms NuSeal.EncodedOriginalNativeMain.gcGates
#print axioms NuSeal.EncodedOriginalNativeMain.sourceAlgorithms
#print axioms NuSeal.EncodedOriginalNativeMain.gcAlgorithms
#print axioms NuSeal.EncodedOriginalNativeMain.programs
#print axioms NuSeal.EncodedOriginalNativeMain.goodMassIndices
#print axioms NuSeal.EncodedOriginalNativeMain.legal_goodMass_indices_finite

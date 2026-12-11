import Theoretical.Primitives.Interfaces.EncodedOriginalPrimitiveAdmissionsSource
import Theoretical.Primitives.Interfaces.EncodedOriginalPrimitiveAdmissionsDecoder
import Theoretical.Primitives.Interfaces.EncodedOriginalPrimitiveAdmissionsReceiverOriginal
import Theoretical.Primitives.EncodedKEHybridAdmission
import Theoretical.Transfer.Encoded.EncodedOriginalClassicalCrypto

/-! All original primitive admissions share one measured-resource monomial.
The source and garbling obfuscators here are actual classical programs, embedded
law-preservingly into the quantum code model. Primitive security and functional
correctness are not discharged or replaced by new semantic assumptions. -/
noncomputable section
namespace NuSeal.EncodedOriginalPrimitiveAdmissions
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedKEHybridAdmission
open EncodedOriginalPayload hiding Bits
open EncodedOriginalQuantumPrograms
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-- The source test is the literal sourceIOTest used by the original main theorem. -/
def originalSourceTest
    {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    {g : Compiler.EvaluatorGraph s a m}
    (p : EncodedOriginalQuantumPrograms.Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
    {ImageST ImageResponse : Type*} [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (hcorrect : p.outer.Correct) (Ca da : Nat) :
    Test (Bits s) :=
  sourceIOTest
    (PublicSourceReduction.rebuild
      (ConcretePublicModel.publicData g N (InnerMatrixScheme.Generated.metadata g N))
      (p.outer.toOT hcorrect).first
      (EncodedOriginalPublicT.typedH g N p.adversary.law)
      (EncodedOriginalPublicT.experiment g N (p.outer.toOT hcorrect) imageOT p.gcIO.law p.rawDecode)
      (EncodedOriginalPublicT.probes g N (p.outer.toOT hcorrect) imageOT p.gcIO.law)
      (inverseThreshold Ca da N) (N+2))
    (PublicSourceReduction.test (ConcretePublicModel.verify g N))

/-- These are the four original admission obligations, using actual program
witnesses under the same fixed resource bound. Receiver admission is asserted
on the original domain; the remaining families are total. -/
structure Admissions
    {s m N r k outerRT outerST keyWidth codeWidth responseWidth dWidth imageST imageResponse : Nat}
    (g : Compiler.EvaluatorGraph s (SourceProgramSerialization.sourceFamilyLength N) m)
    (image : EncodedOTPrograms.Programs r imageST k imageResponse) (himage : image.Correct)
    (p : EncodedOriginalClassicalCrypto.Programs g N r k image.firstCircuit.gates
      outerRT outerST keyWidth codeWidth responseWidth dWidth)
    (sourceIO : ClassicalOracleBackend.Primitive
      (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
        (SourceProgramSerialization.sourceFamilyCapacity N)) s)
    (hcorrect : p.outer.Correct) (bound : Monomial) (Ca da : Nat) : Prop where
  endpoint : ConcreteKEExtraction.Admission g N (payloadWidth g N)
    (p.outer.toOT hcorrect) (image.toCircuitOT himage)
    (fun C => p.toQuantum.gcIO.law (GarblingCircuit.description C))
    (InnerMatrixScheme.Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N))
    (EncodedCommonOracle.Original.typedDecodeFromRaw (r := r) (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) g N p.toQuantum.rawDecode)
    (AllowedTest bound N responseWidth) (fun _ => AllowedTest bound N k) (AllowedTest bound N codeWidth)
  receiver : ∀ hN : 16 ≤ N,
    ((ReceiverInstance.mk g p.toQuantum (QuantumOracleBackend.fromClassical sourceIO) hcorrect).toOriginal hN
      (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
      (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])).originalAdmission
        hN (image.toCircuitOT himage) bound Ca da
  source : AllowedTest bound N s (originalSourceTest p.toQuantum (image.toCircuitOT himage) hcorrect Ca da)
  imageDecoder : ∀ choice tape, AllowedTest bound N imageResponse
    (fun response => pure ((image.toCircuitOT himage).toOT.decode choice tape response))

/-- A larger bound preserves the same tests and the same actual code witnesses. -/
theorem Admissions.mono
    {s m N r k outerRT outerST keyWidth codeWidth responseWidth dWidth imageST imageResponse : Nat}
    {g : Compiler.EvaluatorGraph s (SourceProgramSerialization.sourceFamilyLength N) m}
    {image : EncodedOTPrograms.Programs r imageST k imageResponse} {himage : image.Correct}
    {p : EncodedOriginalClassicalCrypto.Programs g N r k image.firstCircuit.gates
      outerRT outerST keyWidth codeWidth responseWidth dWidth}
    {sourceIO : ClassicalOracleBackend.Primitive
      (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
        (SourceProgramSerialization.sourceFamilyCapacity N)) s}
    {hcorrect : p.outer.Correct} {small large : Monomial} {Ca da : Nat}
    (hbound : small.eval N ≤ large.eval N)
    (h : Admissions g image himage p sourceIO hcorrect small Ca da) :
    Admissions g image himage p sourceIO hcorrect large Ca da := by
  constructor
  · intro pub selector d query
    have he := h.endpoint pub selector d query
    exact ⟨fun context j => AllowedTest.mono hbound (he.sender context j),
      fun j => AllowedTest.mono hbound (he.receiver j),
      fun mask selected => AllowedTest.mono hbound (he.io mask selected)⟩
  · intro hN j
    exact AllowedTest.mono hbound (h.receiver hN j)
  · exact AllowedTest.mono hbound h.source
  · intro choice tape
    exact AllowedTest.mono hbound (h.imageDecoder choice tape)

section Family
variable {s m r k outerRT outerST keyWidth codeWidth responseWidth dWidth imageST imageResponse : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (image : ∀ N, EncodedOTPrograms.Programs (r N) (imageST N) (k N) (imageResponse N))
  (himage : ∀ N, (image N).Correct)
  (p : ∀ N, EncodedOriginalClassicalCrypto.Programs (g N) N (r N) (k N)
    (image N).firstCircuit.gates (outerRT N) (outerST N) (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (sourceIO : ∀ N, ClassicalOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (hcorrect : ∀ N, (p N).outer.Correct)
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k)
  (hfg : PolynomiallyBounded (fun N => (image N).firstCircuit.gates))
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hsourceIO : ClassicalOracleBackend.PolynomialFamily sourceIO)
  (hgcIO : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : QuantumOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : QuantumOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  (himageResponse : PolynomiallyBounded imageResponse)
  (hdecoder : PolynomiallyBounded (fun N => (image N).decoderCircuit.gates))
  (Ca da : Nat) (hCa : 0 < Ca)

include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
  himageResponse hdecoder hCa in
/-- All original admissions are proved from actual primitive code families.
One monomial is fixed before N, public values, hybrid positions and decoder
advice. Honest source and gcIO remain classical throughout. -/
theorem all_classical_admissions_family :
    ∃ bound : Monomial, ∀ N,
      Admissions (g N) (image N) (himage N) (p N) (sourceIO N) (hcorrect N) bound Ca da := by
  let qp := fun N => (p N).toQuantum
  let qs := fun N => QuantumOracleBackend.fromClassical (sourceIO N)
  let imageOT := fun N => (image N).toCircuitOT (himage N)
  have hqs := QuantumOracleBackend.fromClassical_polynomialFamily sourceIO hsourceIO
  have hqgc := QuantumOracleBackend.fromClassical_polynomialFamily (fun N => (p N).gcIO) hgcIO
  obtain ⟨endpointBound, hendpoint⟩ := originalAdmission_family qp hm hr hk hfg houterST hkey hcode hresponse hd
    hsender hqgc hH hfresh imageOT hcorrect
  obtain ⟨receiverBound, hreceiver⟩ := receiverAdmission_family g qp qs hm hr hk hfg houterRT houterST
    hkey hcode hresponse hd hfirst hsender hqs hqgc hH hfresh imageOT Ca da hCa hcorrect
  obtain ⟨sourceBound, hsource⟩ := sourceAdmission_family qp hm hr hk hfg houterRT houterST
    hkey hcode hresponse hd hfirst hsender hqgc hH hfresh imageOT Ca da hCa hcorrect
  obtain ⟨decoderBound, hdecoderBound⟩ := imageDecoder_family image himage hr himageResponse hdecoder
  let left := endpointBound.add receiverBound
  let right := sourceBound.add decoderBound
  let bound := left.add right
  have hle (N : Nat) : endpointBound.eval N ≤ bound.eval N ∧ receiverBound.eval N ≤ bound.eval N ∧
      sourceBound.eval N ≤ bound.eval N ∧ decoderBound.eval N ≤ bound.eval N := by
    have hl := endpointBound.eval_add receiverBound N
    have hr' := sourceBound.eval_add decoderBound N
    have hall := left.eval_add right N
    dsimp only [bound, left, right] at *
    omega
  refine ⟨bound, fun N => ?_⟩
  constructor
  · intro pub selector d query
    have he := hendpoint N pub selector d query
    exact ⟨fun context j => AllowedTest.mono (hle N).1 (he.sender context j),
      fun j => AllowedTest.mono (hle N).1 (he.receiver j),
      fun mask selected => AllowedTest.mono (hle N).1 (he.io mask selected)⟩
  · intro hN j
    exact AllowedTest.mono (hle N).2.1 (hreceiver N hN j)
  · exact AllowedTest.mono (hle N).2.2.1 (hsource N)
  · intro choice tape
    exact AllowedTest.mono (hle N).2.2.2 (hdecoderBound N choice tape)

end Family
end NuSeal.EncodedOriginalPrimitiveAdmissions

#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.originalSourceTest
#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.Admissions
#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.Admissions.mono
#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.all_classical_admissions_family

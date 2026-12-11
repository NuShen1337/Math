import Theoretical.Primitives.EncodedClassicalOriginalReceiverResources
import Theoretical.Transfer.Classical.EncodedClassicalOriginalAdmissionClass
import Theoretical.Primitives.Interfaces.EncodedOriginalPrimitiveAdmissionsReceiverOriginal

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Literal original receiver admission with actual classical witnesses. The
semantic record and valid-index transport remain the original ReceiverInstance;
only the realizability predicate requires fair-tape NAND programs. One bound
precedes every index and hybrid position, using the proved finite-max argument. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalReceiver
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedClassicalOriginalAdmission
open EncodedClassicalOriginalPrograms EncodedOriginalPrimitiveAdmissions
open EncodedOriginalQuantumPrograms hiding Programs encryptionImplementation hImplementation
open EncodedOriginalPayload hiding Bits
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Exactly the original recipe and complete public T, at the original schedule. -/
def originalAdmission
    {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    (hN : 16 ≤ N)
    (data : ReceiverInstance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth
      (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN))
    {ImageST ImageResponse : Type*} [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (bound : Monomial) (Ca da : Nat) : Prop :=
  ∀ j : Fin (CompiledPublicData.length data.graph N),
    AllowedTest bound N keyWidth
      (((PublicSourceReduction.recipe
        (fun point => EncodedReceiverChallengeOriginalRawContext.obfuscate N hN data.source
          ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point)))
        (ConcretePublicModel.publicData data.graph N (InnerMatrixScheme.Generated.metadata data.graph N))
        (ConcretePublicModel.witness data.graph N (Extra := InnerMatrixScheme.Generated.Extra data.graph N))).receiverExperiment
          (data.programs.outer.toOT data.correct).first).challengeTest j
        (PublicExtraction.test (EncodedOriginalPublicT.typedH data.graph N data.programs.adversary.law)
          (EncodedOriginalPublicT.experiment data.graph N (data.programs.outer.toOT data.correct)
            imageOT data.programs.gcIO.law data.programs.rawDecode)
          (EncodedOriginalPublicT.probes data.graph N (data.programs.outer.toOT data.correct)
            imageOT data.programs.gcIO.law)
          (ConcretePublicModel.verify data.graph N) (inverseThreshold Ca da N) (N+2)))


/-- The pointwise witness is the actual classical compiled receiver program. -/
theorem originalAdmission_of_measuredResource
    (N : Nat) (hN : 16 ≤ N)
    {s m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
    (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
    (source : ClassicalOracleBackend.Primitive (SourcePaddingCircuit.originalDescriptorLength N hN) s)
    {ImageST ImageResponse : Type*} [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (hcorrect : p.outer.Correct)
    (bound : Monomial) (Ca da : Nat) (hCa : 0 < Ca)
    (hresource : ∀ j : Fin (CompiledPublicData.length g N),
      (compileTest g N (SourcePaddingCircuit.originalCapacity N hN) p source
        ⟨0, SourceProgramSerialization.originalLength_pos N hN⟩ imageOT j
        (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)).measuredResource
          ≤ bound.eval N) :
    originalAdmission hN (ReceiverInstance.mk g p.toQuantum (QuantumOracleBackend.fromClassical source) hcorrect)
      imageOT bound Ca da := by
  intro j
  refine ⟨compileTest g N (SourcePaddingCircuit.originalCapacity N hN) p source
    ⟨0,SourceProgramSerialization.originalLength_pos N hN⟩ imageOT j
    (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega), hresource j, ?_⟩
  intro challenge
  rw [compileTest_law_eq, EncodedOriginalQuantumReceiverFamily.compileTest_original N hN]
  exact EncodedOriginalQuantumReceiver.compileTest_law N hN g p.toQuantum
    (QuantumOracleBackend.fromClassical source) imageOT hcorrect j
    (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega) challenge

/-- Transport touches only dimensions and the existing semantic record; the
compiled-program witness remains classical. -/
theorem toOriginal_admission
    {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity : Nat}
    (g : Compiler.EvaluatorGraph s a m)
    (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
    (source : ClassicalOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s)
    (hcorrect : p.outer.Correct)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN)
    (seed : Fin a) (hseed : seed.val = 0)
    {ImageST ImageResponse : Type*} [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (bound : Monomial)
    (Ca da : Nat) (hCa : 0 < Ca)
    (hresource : ∀ j : Fin (CompiledPublicData.length g N),
      (compileTest g N capacity p source seed imageOT j
        (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)).measuredResource
          ≤ bound.eval N) :
    originalAdmission hN
      ((ReceiverInstance.mk g p.toQuantum (QuantumOracleBackend.fromClassical source) hcorrect).toOriginal hN ha hc)
      imageOT bound Ca da := by
  subst a
  subst capacity
  have hseed' : seed = ⟨0, SourceProgramSerialization.originalLength_pos N hN⟩ := Fin.ext hseed
  subst seed
  exact originalAdmission_of_measuredResource N hN g p source imageOT hcorrect bound Ca da hCa hresource

section Family
variable {s m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (p : ∀ N, Programs (g N) N (r N) (k N) (fg N) (outerRT N) (outerST N)
    (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (sourceIO : ∀ N, ClassicalOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hsourceIO : ClassicalOracleBackend.PolynomialFamily sourceIO)
  (hgcIO : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  {ImageST ImageResponse : Nat → Type*}
  [fintypeImageST : ∀ N, Fintype (ImageST N)] [nonemptyImageST : ∀ N, Nonempty (ImageST N)]
  [fintypeImageResponse : ∀ N, Fintype (ImageResponse N)]
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (Ca da : Nat) (hCa : 0<Ca)


omit fintypeImageST nonemptyImageST fintypeImageResponse in
include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh in
/-- The finite maximizer is one legitimate nonuniform classical program family. -/
theorem receiver_family_envelope
    [∀ N, Fintype (ImageST N)] [∀ N, Nonempty (ImageST N)] [∀ N, Fintype (ImageResponse N)] :
    ∃ bound : Monomial, ∀ N (j : Fin (CompiledPublicData.length (g N) N)),
      (compileTest (g N) N (SourceProgramSerialization.sourceFamilyCapacity N) (p N) (sourceIO N)
        (SourceProgramSerialization.sourceFamilySeed N) (imageOT N) j
        (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)).measuredResource
          ≤ bound.eval N := by
  let : ∀ N, Nonempty (Fin (CompiledPublicData.length (g N) N)) := fun N =>
    ⟨⟨0, by
      unfold CompiledPublicData.length KEWitnessEncoding.generatedWitnessLength KEWitnessEncoding.witnessLength
      omega⟩⟩
  apply FiniteFamilyResourceEnvelope.uniform_of_every_selection
    (fun N => Fin (CompiledPublicData.length (g N) N))
  intro selected
  exact family_polynomial g p sourceIO hm hr hk hfg houterRT houterST hkey hcode hresponse hd
    hfirst hsender hsourceIO hgcIO hH hfresh imageOT selected Ca da hCa

include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh hCa in
/-- All original receiver tests are admitted classically under one fixed bound.
Only actual supplied classical primitive families and original dimensions occur
as efficiency premises; no whole-wrapper admission/resource field is required. -/
theorem receiverAdmission_family (hcorrect : ∀ N, (p N).outer.Correct) :
    ∃ bound : Monomial, ∀ N (hN : 16 ≤ N),
      originalAdmission hN
        ((ReceiverInstance.mk (g N) (p N).toQuantum (QuantumOracleBackend.fromClassical (sourceIO N))
          (hcorrect N)).toOriginal hN
          (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
          (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN]))
        (imageOT N) bound Ca da := by
  obtain ⟨bound,hbound⟩ := receiver_family_envelope g p sourceIO hm hr hk hfg houterRT houterST
    hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh imageOT Ca da hCa
  refine ⟨bound, fun N hN => ?_⟩
  exact toOriginal_admission (g N) (p N) (sourceIO N) (hcorrect N) hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])
    (SourceProgramSerialization.sourceFamilySeed N) rfl (imageOT N) bound Ca da hCa (hbound N)

end Family
end NuSeal.EncodedClassicalOriginalReceiver

#print axioms NuSeal.EncodedClassicalOriginalReceiver.originalAdmission
#print axioms NuSeal.EncodedClassicalOriginalReceiver.originalAdmission_of_measuredResource
#print axioms NuSeal.EncodedClassicalOriginalReceiver.toOriginal_admission
#print axioms NuSeal.EncodedClassicalOriginalReceiver.receiver_family_envelope
#print axioms NuSeal.EncodedClassicalOriginalReceiver.receiverAdmission_family

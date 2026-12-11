import Theoretical.Transfer.FiniteFamilyResourceEnvelope
import Theoretical.Primitives.EncodedKEHybridAdmissionClass
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumReceiverFamily

/-! A single resource envelope covers all receiver hybrid positions. The finite
maximizer selection is a nonuniform family to which the derived whole-program
resource theorem applies, so no quantifier exchange is assumed. -/
noncomputable section
namespace NuSeal.EncodedOriginalPrimitiveAdmissions
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedKEHybridAdmission
open EncodedOriginalQuantumPrograms
open EncodedOriginalPayload hiding Bits

section Family
variable {s m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (p : ∀ N, Programs (g N) N (r N) (k N) (fg N) (outerRT N) (outerST N)
    (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (sourceIO : ∀ N, QuantumOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hsourceIO : QuantumOracleBackend.PolynomialFamily sourceIO)
  (hgcIO : QuantumOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : QuantumOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : QuantumOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (Ca da : Nat) (hCa : 0<Ca)


include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh in
/-- The bound precedes every security parameter and every hybrid index. -/
theorem receiver_family_envelope :
    ∃ bound : Monomial, ∀ N (j : Fin (CompiledPublicData.length (g N) N)),
      (EncodedOriginalQuantumReceiverFamily.compileTest (g N) N
        (SourceProgramSerialization.sourceFamilyCapacity N)
        (SourceProgramSerialization.sourceFamilySeed N) (p N) (sourceIO N) (imageOT N) j
        (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)).measuredResource
          ≤ bound.eval N := by
  let : ∀ N, Nonempty (Fin (CompiledPublicData.length (g N) N)) := fun N =>
    ⟨⟨0, by
      unfold CompiledPublicData.length KEWitnessEncoding.generatedWitnessLength KEWitnessEncoding.witnessLength
      omega⟩⟩
  apply FiniteFamilyResourceEnvelope.uniform_of_every_selection
    (fun N => Fin (CompiledPublicData.length (g N) N))
  intro selected
  exact EncodedOriginalQuantumReceiverFamily.family_polynomial g p sourceIO
    hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
    imageOT selected Ca da hCa

end Family

/-- Literal pointwise original receiver admission, retaining the original
source compiler, correlated recipe, hybrid challenge and complete public T. -/
theorem receiverAdmission_of_measuredResource
    (N : Nat) (hN : 16 ≤ N)
    {s m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
    (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
    (sourceIO : QuantumOracleBackend.Primitive (SourcePaddingCircuit.originalDescriptorLength N hN) s)
    {ImageST ImageResponse : Type*} [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (hcorrect : p.outer.Correct)
    (bound : Monomial) (Ca da : Nat) (hCa : 0 < Ca)
    (j : Fin (CompiledPublicData.length g N))
    (hresource :
      (EncodedOriginalQuantumReceiverFamily.compileTest g N
        (SourcePaddingCircuit.originalCapacity N hN)
        ⟨0, SourceProgramSerialization.originalLength_pos N hN⟩ p sourceIO imageOT j
        (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)).measuredResource
          ≤ bound.eval N) :
    AllowedTest bound N keyWidth
      (((PublicSourceReduction.recipe
        (fun point => EncodedReceiverChallengeOriginalRawContext.obfuscate N hN sourceIO
          ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point)))
        (ConcretePublicModel.publicData g N (InnerMatrixScheme.Generated.metadata g N))
        (ConcretePublicModel.witness g N (Extra := InnerMatrixScheme.Generated.Extra g N))).receiverExperiment
          (p.outer.toOT hcorrect).first).challengeTest j
        (PublicExtraction.test (EncodedOriginalPublicT.typedH g N p.adversary.law)
          (EncodedOriginalPublicT.experiment g N (p.outer.toOT hcorrect) imageOT p.gcIO.law p.rawDecode)
          (EncodedOriginalPublicT.probes g N (p.outer.toOT hcorrect) imageOT p.gcIO.law)
          (ConcretePublicModel.verify g N) (inverseThreshold Ca da N) (N+2))) := by
  rw [EncodedOriginalQuantumReceiverFamily.compileTest_original] at hresource
  exact ⟨EncodedOriginalQuantumReceiver.compileTest N hN g p sourceIO imageOT j
    (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega), hresource,
    fun challenge => EncodedOriginalQuantumReceiver.compileTest_law N hN g p sourceIO imageOT hcorrect j
      (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega) challenge⟩

end NuSeal.EncodedOriginalPrimitiveAdmissions

#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.receiver_family_envelope
#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.receiverAdmission_of_measuredResource

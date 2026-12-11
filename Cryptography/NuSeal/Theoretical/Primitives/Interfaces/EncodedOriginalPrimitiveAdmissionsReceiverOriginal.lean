import Theoretical.Primitives.Interfaces.EncodedOriginalPrimitiveAdmissionsReceiver

/-! The all-index receiver resource theorem specializes to the literal original
receiver test for N ≥ 16. This record only packages the already supplied code
and its honest OT correctness; equality transport changes no program or law. -/
noncomputable section
namespace NuSeal.EncodedOriginalPrimitiveAdmissions
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedKEHybridAdmission
open EncodedOriginalQuantumPrograms
open EncodedOriginalPayload hiding Bits

structure ReceiverInstance
    (s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity : Nat) where
  graph : Compiler.EvaluatorGraph s a m
  programs : Programs graph N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth
  source : QuantumOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s
  correct : programs.outer.Correct

namespace ReceiverInstance
variable {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity : Nat}

def toOriginal
    (data : ReceiverInstance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN) :
    ReceiverInstance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth
      (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN) :=
  hc ▸ ha ▸ data

/-- Exactly the original recipe and complete public T, at the original schedule. -/
def originalAdmission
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

/-- Equality transport preserves the actual program witness and all its laws. -/
theorem toOriginal_admission
    (data : ReceiverInstance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN)
    (seed : Fin a) (hseed : seed.val = 0)
    {ImageST ImageResponse : Type*} [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (bound : Monomial)
    (Ca da : Nat) (hCa : 0 < Ca)
    (hresource : ∀ j : Fin (CompiledPublicData.length data.graph N),
      (EncodedOriginalQuantumReceiverFamily.compileTest data.graph N capacity seed data.programs data.source
        imageOT j (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)).measuredResource
          ≤ bound.eval N) :
    (data.toOriginal hN ha hc).originalAdmission hN imageOT bound Ca da := by
  subst a
  subst capacity
  have hseed' : seed = ⟨0, SourceProgramSerialization.originalLength_pos N hN⟩ := Fin.ext hseed
  subst seed
  intro j
  exact receiverAdmission_of_measuredResource N hN data.graph data.programs data.source imageOT data.correct
    bound Ca da hCa j (hresource j)

end ReceiverInstance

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
  [∀ N, Fintype (ImageST N)] [∀ N, Nonempty (ImageST N)] [∀ N, Fintype (ImageResponse N)]
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (Ca da : Nat) (hCa : 0<Ca)



include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh hCa in
/-- One monomial admits the literal original receiver tests for all valid N and
all hybrid positions. Every complete-program resource bound is derived. -/
theorem receiverAdmission_family (hcorrect : ∀ N, (p N).outer.Correct) :
    ∃ bound : Monomial, ∀ N (hN : 16 ≤ N),
      ((ReceiverInstance.mk (g N) (p N) (sourceIO N) (hcorrect N)).toOriginal hN
        (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
        (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])).originalAdmission
          hN (imageOT N) bound Ca da := by
  obtain ⟨bound, hbound⟩ := receiver_family_envelope g p sourceIO
    hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
    imageOT Ca da hCa
  refine ⟨bound, fun N hN => ?_⟩
  exact ReceiverInstance.toOriginal_admission
    (ReceiverInstance.mk (g N) (p N) (sourceIO N) (hcorrect N)) hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])
    (SourceProgramSerialization.sourceFamilySeed N) rfl (imageOT N) bound Ca da hCa (hbound N)

end Family

end NuSeal.EncodedOriginalPrimitiveAdmissions

#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.ReceiverInstance
#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.ReceiverInstance.toOriginal
#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.ReceiverInstance.originalAdmission
#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.ReceiverInstance.toOriginal_admission

#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.receiverAdmission_family

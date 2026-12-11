import Theoretical.Transfer.Classical.EncodedClassicalOriginalEndpointPrograms
import Theoretical.Primitives.EncodedKEHybridAdmissionResources
import Theoretical.Transfer.Classical.EncodedClassicalOriginalProgramsResources

/-! Literal admission of the original endpoint tests, with one fixed resource
bound before every public value, selector, description, query and hybrid index.
Only actual primitive program bounds and original polynomial dimensions occur
as efficiency premises. Primitive security comparisons remain separate. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalAdmission
open EncodedOracleDAG FiniteRealLaw EncodedClassicalOriginalPrograms WrapperResources
open EncodedOriginalQuantumPrograms hiding Programs
open EncodedKEHybridAdmission hiding AllowedTest allowedTest_family_programs endpointAdmissible_of_measuredResources
open EncodedOriginalPayload hiding Bits

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

section Family
variable {s a m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat → Nat}
  {g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N)}
  (p : ∀ N, Programs (g N) N (r N) (k N) (fg N) (outerRT N) (outerST N)
    (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (houterST : PolynomiallyBounded outerST) (hkey : PolynomiallyBounded keyWidth)
  (hcode : PolynomiallyBounded codeWidth) (hresponse : PolynomiallyBounded responseWidth)
  (hd : PolynomiallyBounded dWidth)
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hgcIO : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  {ImageST ImageResponse : Nat → Type*}
  [∀ N, Fintype (ImageST N)] [∀ N, Nonempty (ImageST N)] [∀ N, Fintype (ImageResponse N)]
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (hcorrect : ∀ N, (p N).outer.Correct)

include hm hr hk hfg houterST hkey hcode hresponse hd hsender hgcIO hH hfresh in
/-- The bound is fixed before all nonuniform values. Every sender context and
position, receiver position, and IO mask/selected-label choice is retained. -/
theorem endpointAdmissible_family :
    ∃ bound : Monomial, ∀ N (pub : OriginalPublic (g N) N (keyWidth N))
      (d : Bits (dWidth N)) (selector : Bits (ConcreteKEExtraction.L (g N) N))
      (input : Bits (knownWidth (g N) N)),
      KE.EndpointAdmissible ((p N).outer.toOT (hcorrect N)) (imageOT N).toOT.first
        ((fun C => (p N).toQuantum.gcIO.law (GarblingCircuit.description C)) ∘
          GarblingCircuit.optionCode (imageOT N).firstCircuit)
        (ConcreteKEExtraction.circuit (g N) N (payloadWidth (g N) N)) pub.2 selector input
        (originalTest (p N).toQuantum (imageOT N) (hcorrect N) pub d)
        (AllowedTest bound N (responseWidth N)) (fun _ => AllowedTest bound N (k N))
        (AllowedTest bound N (codeWidth N)) := by
  obtain ⟨primitiveBound,hprimitive⟩ := Programs.implementation_family_envelope
    p hm hr houterST hkey hresponse hsender hgcIO hH hfresh
  obtain ⟨sourceBound,hsource⟩ := EncodedKEHybrid.AdmissionResources.original_family_envelope
    s a m r k fg keyWidth codeWidth responseWidth dWidth g
    hm hr hk hfg hkey hcode hresponse hd imageOT primitiveBound
  obtain ⟨bound,hbound⟩ := polynomiallyBounded_comp
    (f := EncodedClassicalOriginalBackendBudget.compileBudget) (g := fun N => sourceBound.eval N)
    EncodedClassicalOriginalBackendBudget.compileBudget_polynomiallyBounded
    (show PolynomiallyBounded (fun N => sourceBound.eval N) from ⟨sourceBound,fun _ => Nat.le_refl _⟩)
  refine ⟨bound,?_⟩
  intro N pub d selector input
  have hprice : ∀ op, ((p N).commonImplementation op).measuredResource ≤ primitiveBound.eval N := by
    intro op
    exact hprimitive N (Sum.inl op)
  obtain ⟨hs,hi,hrc⟩ := hsource N pub d
    (fun op => ((p N).commonImplementation op).measuredResource) hprice pub.2 selector input
  apply endpointAdmissible_of_measuredResources (p N) (imageOT N) (hcorrect N) bound pub d selector input
  · intro context j
    exact (EncodedClassicalOriginalBackendBudget.compiled_measuredResource_le_of_sum_le
      (p N).commonImplementation (senderSource (imageOT N) pub d selector input context j)
      (sourceBound.eval N) (hs context j)).trans (hbound N)
  · intro j
    exact (EncodedClassicalOriginalBackendBudget.compiled_measuredResource_le_of_sum_le
      (p N).commonImplementation (receiverSource (imageOT N) pub d selector input j)
      (sourceBound.eval N)
      (hrc (imageOT N).firstCircuit (ConcreteKEExtraction.circuit (g N) N (payloadWidth (g N) N)) j)).trans
      (hbound N)
  · intro labels
    exact (EncodedClassicalOriginalBackendBudget.compiled_measuredResource_le_of_sum_le
      (p N).commonImplementation (ioSource (imageOT N) pub d selector labels)
      (sourceBound.eval N) (hi labels)).trans (hbound N)

include hm hr hk hfg houterST hkey hcode hresponse hd hsender hgcIO hH hfresh in
/-- This is the original ConcreteKEExtraction.Admission itself, universally
including P, selector, d and every baseline/probe query. It is proved, not assumed. -/
theorem originalAdmission_family :
    ∃ bound : Monomial, ∀ N,
      ConcreteKEExtraction.Admission (g N) N (payloadWidth (g N) N)
        ((p N).outer.toOT (hcorrect N)) (imageOT N)
        (fun C => (p N).toQuantum.gcIO.law (GarblingCircuit.description C))
        (InnerMatrixScheme.Generated.repeatedPayload (g N) N (OriginalAlgorithms.repeatCount N))
        (EncodedCommonOracle.Original.typedDecodeFromRaw (r := r N) (keyWidth := keyWidth N)
          (codeWidth := codeWidth N) (responseWidth := responseWidth N) (g N) N (p N).toQuantum.rawDecode)
        (AllowedTest bound N (responseWidth N)) (fun _ => AllowedTest bound N (k N))
        (AllowedTest bound N (codeWidth N)) := by
  obtain ⟨bound,hbound⟩ := endpointAdmissible_family p hm hr hk hfg houterST hkey hcode hresponse hd
    hsender hgcIO hH hfresh imageOT hcorrect
  refine ⟨bound,?_⟩
  intro N pub selector d query
  exact hbound N pub d selector
    (KE.queryKnownInput (ConcretePublicModel.statement (g N) N (payloadWidth (g N) N) pub) query)

end Family
end NuSeal.EncodedClassicalOriginalAdmission

#print axioms NuSeal.EncodedClassicalOriginalAdmission.endpointAdmissible_family
#print axioms NuSeal.EncodedClassicalOriginalAdmission.originalAdmission_family

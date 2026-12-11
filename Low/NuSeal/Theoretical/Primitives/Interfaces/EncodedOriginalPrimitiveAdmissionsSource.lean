import Theoretical.Primitives.EncodedKEHybridAdmissionClass
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumProgramsResourcesSource

/-! Actual finite gate witnesses admit the literal original source-iO test.
The single resource bound follows from the supplied primitive program families,
and is fixed before every security parameter. -/
noncomputable section
namespace NuSeal.EncodedOriginalPrimitiveAdmissions
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedKEHybridAdmission
open EncodedOriginalQuantumPrograms
open EncodedOriginalPayload hiding Bits

section Family
variable {s a m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat → Nat}
  {g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N)}
  (p : ∀ N, Programs (g N) N (r N) (k N) (fg N) (outerRT N) (outerST N)
    (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hgcIO : QuantumOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : QuantumOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : QuantumOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  {ImageST ImageResponse : Nat → Type*}
  [∀ N, Fintype (ImageST N)] [∀ N, Nonempty (ImageST N)] [∀ N, Fintype (ImageResponse N)]
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (Ca da : Nat) (hCa : 0<Ca)


include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hgcIO hH hfresh hCa in
/-- Literal source admission at the original inverse-polynomial threshold. -/
theorem sourceAdmission_family (hcorrect : ∀ N, (p N).outer.Correct) :
    ∃ bound : Monomial, ∀ N,
      AllowedTest bound N (s N)
        (sourceIOTest
          (PublicSourceReduction.rebuild
            (ConcretePublicModel.publicData (g N) N (InnerMatrixScheme.Generated.metadata (g N) N))
            ((p N).outer.toOT (hcorrect N)).first
            (EncodedOriginalPublicT.typedH (g N) N (p N).adversary.law)
            (EncodedOriginalPublicT.experiment (g N) N ((p N).outer.toOT (hcorrect N))
              (imageOT N) (p N).gcIO.law (p N).rawDecode)
            (EncodedOriginalPublicT.probes (g N) N ((p N).outer.toOT (hcorrect N))
              (imageOT N) (p N).gcIO.law)
            (inverseThreshold Ca da N) (N+2))
          (PublicSourceReduction.test (ConcretePublicModel.verify (g N) N))) := by
  obtain ⟨bound, hbound⟩ := Programs.compileSourceTest_polynomialFamily
    p hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hgcIO hH hfresh
    imageOT Ca da hCa
  refine ⟨bound, fun N => ⟨(p N).compileSourceTest (imageOT N)
    (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega), hbound N, ?_⟩⟩
  intro code
  exact (p N).compileSourceTest_law (imageOT N) (hcorrect N)
    (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega) code

end Family
end NuSeal.EncodedOriginalPrimitiveAdmissions

#print axioms NuSeal.EncodedOriginalPrimitiveAdmissions.sourceAdmission_family

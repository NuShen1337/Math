import Theoretical.Recovery.EncodedOriginalRecoveryResources

/-! A uniform family theorem for the actual complete independent source trials.
Public parameters are extended below N=16 only to express conventional natural
number families. On every original N≥16, transports preserve the exact graph,
primitive code, sample count, and inverse-polynomial repetition schedule. -/
noncomputable section
namespace NuSeal.EncodedOriginalRecoveryResources
open EncodedOracleDAG EncodedOriginalPayload WrapperResources NandMachineFamilyResources
open EncodedOriginalQuantumPrograms SourceProgramSerialization
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

section Family
variable {s m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (familySourceLength N) (m N))
  (p : ∀ N, Programs (g N) N (r N) (k N) (fg N) (outerRT N) (outerST N)
    (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (source : ∀ N, QuantumOracleBackend.Primitive (familySourceDescriptor N) (s N))
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (Ca da Ce de : Nat) (hCa : 0<Ca) (hCe : 0<Ce)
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
  (hsource : QuantumOracleBackend.PolynomialFamily source)

include hCe hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hgcIO hH hfresh hsource in
/-- One monomial bounds the actual complete R-fold finite gate program on every
original N≥16. R is derived from the inverse-polynomial epsilon, and each trial
contains real isolation, source assembly, source iO, regeneration, H and all
queries. Only supplied component programs and original dimensions are premises. -/
theorem original_bundle_polynomial_envelope :
    ∃ bound : Monomial, ∀ N (hN : 16≤N),
      let g0 := castGraph (familySourceLength_eq N hN) (g N)
      let p0 := castPrograms (familySourceLength_eq N hN) (p N)
      let src := castPrimitiveInput (familySourceDescriptor_eq N hN) (source N)
      let R := FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN)
        (inverseThreshold Ce de N)
      (QuantumOracleBackend.flatCompile
        (EncodedOriginalRecoveryTrials.implementation hN g0 p0 src)
        (EncodedOriginalRecoveryTrials.bundleCircuit (keyWidth := keyWidth N)
          (codeWidth := codeWidth N) (responseWidth := responseWidth N) (dWidth := dWidth N)
          hN g0 (imageOT N) (inverseThreshold Ca da N)
          (inverseThreshold_pos Ca da N hCa) R)).measuredResource ≤ bound.eval N := by
  let R := fun N => FiniteMain.Algorithms.repetitionCount (familySourceLength N)
    (inverseThreshold Ce de N)
  let S := fun N => R N*syntaxBudgetAt (keyWidth := keyWidth N)
    (codeWidth := codeWidth N) (responseWidth := responseWidth N) (dWidth := dWidth N)
    (g N) N (imageOT N) (inverseThreshold Ca da N)
    (inverseThreshold_pos Ca da N hCa) (familySourceGates N)
  let P := fun N => S N*primitiveBudgetAt (p N)
    (EncodedOriginalRecoveryIsolation.tapeWidth (familySourceLength N)) (source N).measuredResource
  let I := fun N : Nat => N^2*N^2
  let O := fun N => R N*(compactSourceDataLength (N^2) (N^2) (familySourceLength N)+
    (originalPublicWidth (g N) N (keyWidth N)+ConcreteKEExtraction.L (g N) N))
  have hrpt : PolynomiallyBounded R := repetitionCount_polynomiallyBounded
    familySourceLength Ce de hCe familySourceLength_polynomiallyBounded
  have hS : PolynomiallyBounded S := polynomiallyBounded_mul hrpt
    (familyTrialSyntax_polynomiallyBounded g imageOT Ca da hCa hm hr hk hfg hkey hcode hresponse hd)
  have hP : PolynomiallyBounded P := polynomiallyBounded_mul hS
    (familyTrialPrimitive_polynomiallyBounded g p source hm hr houterRT houterST hkey hresponse
      hfirst hsender hgcIO hH hfresh hsource)
  have hI : PolynomiallyBounded I :=
    polynomiallyBounded_mul sourceRows_polynomiallyBounded sourceRows_polynomiallyBounded
  have hO : PolynomiallyBounded O := polynomiallyBounded_mul hrpt
    (familyTrialOutput_polynomiallyBounded g hm hkey)
  have hA := polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add hI hO)
      (polynomiallyBounded_add (polynomiallyBounded_add hI hS) hP)) hS) hP
  obtain ⟨bound,hbound⟩ := QuantumOracleBackend.flatCompileBudget_comp_polynomiallyBounded hA
  refine ⟨bound,fun N hN => ?_⟩
  dsimp only
  apply (bundle_flat_measuredResource_le hN
    (castGraph (familySourceLength_eq N hN) (g N)) (imageOT N)
    (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
    (castPrograms (familySourceLength_eq N hN) (p N))
    (castPrimitiveInput (familySourceDescriptor_eq N hN) (source N)) _).trans
  simpa only [I,O,S,P,R,trialSyntaxBudget,trialPrimitiveBudget,
    EncodedOriginalRecoveryTrials.matrixWidth,EncodedOriginalRecoveryTrials.outputWidth,
    EncodedOriginalRecoveryTrials.inputWidth,syntaxBudgetAt_cast,primitiveBudgetAt_cast,
    originalPublicWidth_cast,witnessLength_cast,castPrimitiveInput_measuredResource,
    familySourceGates_eq N hN,familySourceLength_eq N hN] using hbound N

end Family
end NuSeal.EncodedOriginalRecoveryResources

#print axioms NuSeal.EncodedOriginalRecoveryResources.original_bundle_polynomial_envelope

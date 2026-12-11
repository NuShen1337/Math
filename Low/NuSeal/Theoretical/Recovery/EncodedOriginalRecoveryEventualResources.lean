import Theoretical.Recovery.EncodedOriginalRecoveryAdmitted
import Theoretical.Recovery.EncodedOriginalRecoveryResourcesComplete

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Polynomial resources for the exact classical-crypto family used by the
admitted original recovery theorem. Its total source dimensions are preserved;
only the complete ReceiverInstance is transported at the original indices. -/
noncomputable section
namespace NuSeal.EncodedOriginalRecoveryEventualResources
open EncodedOracleDAG WrapperResources NandMachineFamilyResources
open EncodedOriginalQuantumPrograms EncodedOriginalPrimitiveAdmissions
open EncodedOriginalRecoveryResources SourceProgramSerialization
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false

attribute [local irreducible] SourcePaddingCircuit.code UniversalNand.Code.serialize
  SourceProgramSerialization.compactSourceGenerator EncodedOriginalRecoveryComplete.compile

/-- Equality transport of the entire receiver record preserves the exact
syntactic budget, measured primitive budget, and compiled public input size. -/
theorem toOriginal_budgets
    {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity : Nat}
    (data : ReceiverInstance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity)
    (hN : 16 ≤ N) (ha : a = SourcePaddingCircuit.originalLength N hN)
    (hc : capacity = SourcePaddingCircuit.originalCapacity N hN)
    {ImageST ImageResponse : Type*} (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (hpos : 0 < a0) (generatorGates isolationWidth : Nat) :
    syntaxBudgetAt (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth)
      (data.toOriginal hN ha hc).graph N imageOT a0 hpos generatorGates =
      syntaxBudgetAt (keyWidth := keyWidth) (codeWidth := codeWidth)
        (responseWidth := responseWidth) (dWidth := dWidth)
        data.graph N imageOT a0 hpos generatorGates ∧
    primitiveBudgetAt (data.toOriginal hN ha hc).programs isolationWidth
        (data.toOriginal hN ha hc).source.measuredResource =
      primitiveBudgetAt data.programs isolationWidth data.source.measuredResource ∧
    CompilerSignedPayload.compiledInputLength (data.toOriginal hN ha hc).graph N =
      CompilerSignedPayload.compiledInputLength data.graph N := by
  subst a
  subst capacity
  exact ⟨rfl, rfl, rfl⟩

section Arithmetic
variable {s a m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (p : ∀ N, Programs (g N) N (r N) (k N) (fg N) (outerRT N) (outerST N)
    (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  {sourceWidth : Nat → Nat}
  (source : ∀ N, QuantumOracleBackend.Primitive (sourceWidth N) (s N))
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (Ca da : Nat) (hCa : 0 < Ca)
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

include hm hr hk hfg hkey hcode hresponse hd in
theorem syntax_polynomiallyBounded :
    PolynomiallyBounded (fun N => syntaxBudgetAt (keyWidth := keyWidth N)
      (codeWidth := codeWidth N) (responseWidth := responseWidth N) (dWidth := dWidth N)
      (g N) N (imageOT N) (inverseThreshold Ca da N)
      (inverseThreshold_pos Ca da N hCa) (familySourceGates N)) := by
  obtain ⟨hc,hg,hq,_⟩ := rebuild_polynomiallyBounded
    s a m r k fg keyWidth codeWidth responseWidth dWidth g imageOT
    Ca da hCa hm hr hk hfg hkey hcode hresponse hd
  exact polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 2) hc)
      (polynomiallyBounded_add familySourceGates_polynomiallyBounded hg))
    (polynomiallyBounded_add (polynomiallyBounded_const 2) hq)

include hm hr houterRT houterST hkey hresponse hfirst hsender hgcIO hH hfresh hsource in
theorem primitive_polynomiallyBounded (ha : PolynomiallyBounded a) :
    PolynomiallyBounded (fun N => primitiveBudgetAt (p N)
      (EncodedOriginalRecoveryIsolation.tapeWidth (a N)) (source N).measuredResource) := by
  have hi := QuantumOracleBackend.fairBits_polynomialFamily _
    (isolationTape_polynomiallyBounded a ha)
  have ht := QuantumOracleBackend.fairBits_polynomialFamily _
    (EncodedOriginalPublicGeneration.tape_polynomiallyBounded s a m g hm)
  have hf := EncodedOTPrograms.Programs.receiverFirstQuantum_polynomialFamily
    (fun N => (p N).outer) houterRT hkey hfirst
  have hp := Programs.primitiveBudget_polynomiallyBounded
    p hm hr houterST hkey hresponse hsender hgcIO hH hfresh
  exact polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add hi hsource) ht) hf) hp

include hm in
/-- The checker envelope is numerical and accepts the supplied graph's exact
source width, even though the radius extension has a different small-index width. -/
theorem checkedGates_polynomiallyBounded (R : Nat → Nat) (hR : PolynomiallyBounded R) :
    PolynomiallyBounded (fun N => 3 + FinalSourceMatrixTM2.batchGateBound
      (CompilerSignedPayload.compiledInputLength (g N) N) (N^2) 256 (N^2) (sourceFamilyRadius N) (R N)) := by
  have hL := CompilerSignedPayload.compiledInputLength_polynomiallyBounded g hm
  have hcheck := FinalSourceMatrixCircuit.gateBound_polynomiallyBounded
    sourceRows_polynomiallyBounded (polynomiallyBounded_const 256)
    sourceRows_polynomiallyBounded sourceFamilyMagnitude_polynomiallyBounded
  have hg : PolynomiallyBounded (fun N => FinalSourceMatrixTM2.gateBound
      (CompilerSignedPayload.compiledInputLength (g N) N) (N^2) 256 (N^2) (sourceFamilyRadius N)) :=
    polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_const 500)
        (polynomiallyBounded_pow (polynomiallyBounded_add hL (polynomiallyBounded_const 1)) 5))
      (polynomiallyBounded_mul (polynomiallyBounded_const 4) familySourceLength_polynomiallyBounded))
      (polynomiallyBounded_const 3)) hcheck
  exact polynomiallyBounded_add (polynomiallyBounded_const 3)
    (polynomiallyBounded_add (polynomiallyBounded_mul hR
      (polynomiallyBounded_add hg (polynomiallyBounded_mul (polynomiallyBounded_const 8)
        (polynomiallyBounded_add familySourceLength_polynomiallyBounded
          (polynomiallyBounded_const 1))))) (polynomiallyBounded_const 3))
end Arithmetic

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
  (Ca da Ce de : Nat) (hCa : 0 < Ca) (hCe : 0 < Ce)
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

include hCe hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh in
/-- One monomial bounds the actual Complete.compile of Admitted.originalData.
The primitive families are exactly the classical source and garbling programs,
quantum H and fresh decoder, and honest OT programs in the admission theorem.
No whole-wrapper resource hypothesis or replacement graph is used. -/
theorem original_complete_polynomial_envelope :
    ∃ bound : Monomial, ∀ N (hN : 16 ≤ N),
      let data := EncodedOriginalRecoveryAdmitted.originalData g image p sourceIO hcorrect N hN
      let R := FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN)
        (inverseThreshold Ce de N)
      (EncodedOriginalRecoveryComplete.compile hN data.graph data.programs data.source
        ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N)
        (inverseThreshold_pos Ca da N hCa) R).measuredResource ≤ bound.eval N := by
  let qp := fun N => (p N).toQuantum
  let qs := fun N => QuantumOracleBackend.fromClassical (sourceIO N)
  let imageOT := fun N => (image N).toCircuitOT (himage N)
  let R := fun N => FiniteMain.Algorithms.repetitionCount (SourceProgramSerialization.sourceFamilyLength N)
    (inverseThreshold Ce de N)
  let G := fun N => 3 + FinalSourceMatrixTM2.batchGateBound
    (CompilerSignedPayload.compiledInputLength (g N) N) (N^2) 256 (N^2) (sourceFamilyRadius N) (R N)
  let S := fun N => R N * syntaxBudgetAt (keyWidth := keyWidth N)
    (codeWidth := codeWidth N) (responseWidth := responseWidth N) (dWidth := dWidth N)
    (g N) N (imageOT N) (inverseThreshold Ca da N)
    (inverseThreshold_pos Ca da N hCa) (familySourceGates N) + G N
  let P := fun N => S N * primitiveBudgetAt (qp N)
    (EncodedOriginalRecoveryIsolation.tapeWidth (SourceProgramSerialization.sourceFamilyLength N))
    (qs N).measuredResource
  let I := fun N : Nat => N^2*N^2
  let O := fun N => SourceProgramSerialization.sourceFamilyLength N + 1
  have hqs := QuantumOracleBackend.fromClassical_polynomialFamily sourceIO hsourceIO
  have hqgc := QuantumOracleBackend.fromClassical_polynomialFamily (fun N => (p N).gcIO) hgcIO
  have hrpt : PolynomiallyBounded R := repetitionCount_polynomiallyBounded
    SourceProgramSerialization.sourceFamilyLength Ce de hCe
    SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
  have hG : PolynomiallyBounded G := checkedGates_polynomiallyBounded g hm R hrpt
  have hS : PolynomiallyBounded S := polynomiallyBounded_add (polynomiallyBounded_mul hrpt
    (syntax_polynomiallyBounded g imageOT Ca da hCa hm hr hk hfg hkey hcode hresponse hd)) hG
  have hP : PolynomiallyBounded P := polynomiallyBounded_mul hS
    (primitive_polynomiallyBounded g qp qs hm hr houterRT houterST hkey hresponse
      hfirst hsender hqgc hH hfresh hqs SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded)
  have hI : PolynomiallyBounded I :=
    polynomiallyBounded_mul sourceRows_polynomiallyBounded sourceRows_polynomiallyBounded
  have hO : PolynomiallyBounded O := polynomiallyBounded_add
    SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded (polynomiallyBounded_const 1)
  have hA := polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add hI hO)
      (polynomiallyBounded_add (polynomiallyBounded_add hI hS) hP)) hS) hP
  obtain ⟨bound,hbound⟩ := QuantumOracleBackend.flatCompileBudget_comp_polynomiallyBounded hA
  refine ⟨bound, fun N hN => ?_⟩
  dsimp only
  let data := EncodedOriginalRecoveryAdmitted.originalData g image p sourceIO hcorrect N hN
  have hlength : SourceProgramSerialization.sourceFamilyLength N =
      SourcePaddingCircuit.originalLength N hN := by
    simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN]
  have hcapacity : SourceProgramSerialization.sourceFamilyCapacity N =
      SourcePaddingCircuit.originalCapacity N hN := by
    simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN]
  have htransport := toOriginal_budgets
    (ReceiverInstance.mk (g N) (qp N) (qs N) (hcorrect N)) hN hlength hcapacity
    (imageOT N) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
    (sourceGates hN) (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN))
  have hsyntax : syntaxBudgetAt (keyWidth := keyWidth N) (codeWidth := codeWidth N)
      (responseWidth := responseWidth N) (dWidth := dWidth N) data.graph N (imageOT N)
      (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa) (sourceGates hN) =
      syntaxBudgetAt (keyWidth := keyWidth N) (codeWidth := codeWidth N)
        (responseWidth := responseWidth N) (dWidth := dWidth N) (g N) N (imageOT N)
        (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa) (sourceGates hN) := htransport.1
  have hprimitive : primitiveBudgetAt data.programs
      (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN))
      data.source.measuredResource = primitiveBudgetAt (qp N)
        (EncodedOriginalRecoveryIsolation.tapeWidth (SourcePaddingCircuit.originalLength N hN))
        (qs N).measuredResource := htransport.2.1
  have hinput : CompilerSignedPayload.compiledInputLength data.graph N =
      CompilerSignedPayload.compiledInputLength (g N) N := htransport.2.2
  have hrad : sourceFamilyRadius N = (generatedSourceParameters N hN).radius := by
    simp [sourceFamilyRadius, hN]
  apply (complete_flat_measuredResource_le hN data.graph (imageOT N)
    (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa) data.programs data.source _).trans
  dsimp only [trialSyntaxBudget, trialPrimitiveBudget,
    EncodedOriginalRecoveryOutput.checkedGateBound, EncodedOriginalRecoveryTrials.matrixWidth]
  rw [hsyntax, hprimitive, hinput]
  simpa only [I, O, S, P, R, G, familySourceGates_eq N hN, hlength, hrad] using hbound N
end Family
end NuSeal.EncodedOriginalRecoveryEventualResources

#print axioms NuSeal.EncodedOriginalRecoveryEventualResources.toOriginal_budgets
#print axioms NuSeal.EncodedOriginalRecoveryEventualResources.syntax_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalRecoveryEventualResources.primitive_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalRecoveryEventualResources.checkedGates_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalRecoveryEventualResources.original_complete_polynomial_envelope

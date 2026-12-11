import Theoretical.Recovery.EncodedOriginalRecoveryEventualCombined
import Theoretical.Primitives.EncodedOTSupportMenuSparse
import Theoretical.Transfer.Encoded.EncodedOriginalConditionalMenu

/-! Conditional original-source exclusion at actual protected OT roles (§10.4).
The solver is the actual compiled recovery program. External PCP/Karp content
is limited to decision-preserving, matrix-only NAND maps and their gate bounds.
No complexity separation or SAT-witness algorithm is assumed. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedOriginalConditionalMain
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalPrimitiveAdmissions EncodedKEHybridAdmission EncodedOriginalQuantumPrograms
open EncodedOriginalRecoveryAdmitted FiniteMain.Algorithms

noncomputable local instance extraFintype {s a m N : Nat}
    {g : Compiler.EvaluatorGraph s a m} : Fintype (InnerMatrixScheme.Generated.Extra g N) := inferInstance

/-- Only the original six primitive comparisons and source functionality.
There are no extraction, source-test, menu, or receiver-wrapper admissions. -/
structure PrimitiveSecurity
    {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    (hN : 16≤N)
    (data : ReceiverInstance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth
      (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN))
    {ImageST : Type*} {imageResponseWidth : Nat}
    [Fintype ImageST] [Nonempty ImageST]
    (imageOT : CircuitOT r k fg ImageST (Bits imageResponseWidth)) (bound : Monomial)
    (outerSender outerReceiver imageSender imageReceiver gcGap sourceGap : ℝ) : Prop where
  outerSender : (data.programs.outer.toOT data.correct).SenderKernelBound
    (AllowedTest bound N responseWidth) outerSender
  outerReceiver : KernelComparison (AllowedTest bound N keyWidth) outerReceiver
    ((uniform (Bits outerRT)).map ((data.programs.outer.toOT data.correct).first false))
    ((uniform (Bits outerRT)).map ((data.programs.outer.toOT data.correct).first true))
  imageSender : imageOT.toOT.SenderBound
    (fun test => AllowedTest bound N imageResponseWidth (fun response => pure (test response))) imageSender
  imageReceiver : ∀ j : Fin (ConcreteKEExtraction.arity data.graph N
    (OriginalAlgorithms.payloadLength N hN data.graph)),
    KernelComparison (AllowedTest bound N k) imageReceiver
      ((uniform (Bits r)).map (imageOT.toOT.first false))
      ((uniform (Bits r)).map (imageOT.toOT.first true))
  gcIO : GarblingCircuit.NandIOBound
    (fun C : ConcreteKEExtraction.GCExecutable data.graph N
      (OriginalAlgorithms.payloadLength N hN data.graph) r k fg =>
      data.programs.gcIO.law (GarblingCircuit.description C))
    (AllowedTest bound N codeWidth) gcGap
  sourceIO : SourceIOBound (SourcePaddingCircuit.originalCompiler N hN).run
    (SourcePaddingCircuit.originalCompiler N hN).size
    (EncodedOriginalRecoverySource.typedSourceIO hN data.source) (AllowedTest bound N s) sourceGap
  sourceCorrect : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run
    (EncodedOriginalRecoverySource.typedSourceIO hN data.source) (CompiledSourceRecovery.execute data.graph)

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
  (Ca da Ce de : Nat) (hCa : 0<Ca) (hCe : 0<Ce)



/-- Exactly the complete recovery program already proved polynomial and correct. -/
def solver (N : Nat) (hN : 16≤N) :
    QuantumOracleBackend.Primitive (EncodedOTSupportMenu.matrixWidth N)
      (EncodedOTSupportMenu.answerWidth N hN+1) :=
  let data := originalData g image p sourceIO hcorrect N hN
  EncodedOriginalRecoveryComplete.compile hN data.graph data.programs data.source
    ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
    (repetitionCount (SourcePaddingCircuit.originalLength N hN) (inverseThreshold Ce de N))

/-- Original KeyGen/H good mass, with the actual noisy metadata and payloads. -/
def goodMassAt (N : Nat) (hN : 16≤N) : ℝ :=
  let data := originalData g image p sourceIO hcorrect N hN
  let A := EncodedOriginalRecoverySource.algorithms hN data.graph data.programs data.source data.correct
    ((image N).toCircuitOT (himage N))
  (freshContext A.keyLaw A.prepare).prob (PublicExtraction.Good A.experiment (inverseThreshold Ca da N))

/-- The original legal dyadic good-mass set. Membership is used only in proofs,
and is never queried by the solver or the all-coordinate menu receiver. -/
def goodMassIndices : Set Nat :=
  {N | ∃ hlegal : ActualRoleLegalIndex N,
    (inverseThreshold Ce de N : ℝ) ≤ goodMassAt g image himage p sourceIO hcorrect Ca da N hlegal.1}

theorem solver_no (N : Nat) (hN : 16≤N) :
    EncodedOTSupportMenu.SolverNo hN (solver g image himage p sourceIO hcorrect Ca da Ce de hCa N hN) := by
  unfold solver
  let data := originalData g image p sourceIO hcorrect N hN
  exact EncodedOTSupportMenu.recovery_solverNo hN data.graph data.programs data.source data.correct
    ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
    (repetitionCount (SourcePaddingCircuit.originalLength N hN) (inverseThreshold Ce de N))

variable (C d D roleCutoff cutoff Ag kg jg : Nat) (hC : 16≤C) (hdMenu : 1≤d) (hD : 1≤D)
  (kappa : Nat → Nat)
  (hrole : ∀ N, ActualRoleLegalIndex N → roleCutoff≤N → N≤kappa N ∧ kappa N≤N^D)
  (supportR supportK supportCap : Nat → Nat) (SupportST SupportV : Nat → Type*)
  [∀ lam, Fintype (SupportST lam)] [∀ lam, Nonempty (SupportST lam)] [∀ lam, Fintype (SupportV lam)]
  (supportOT : ∀ lam, CircuitOT (supportR lam) (supportK lam) (supportCap lam) (SupportST lam) (SupportV lam))
  (supportAllowed : ∀ lam, (SupportV lam → Bool) → Prop) (supportRho : Nat → ℝ)
  (hsupportSender : ∀ lam, lam ∈ actualRoleIndices kappa → cutoff≤lam →
    (supportOT lam).toOT.SenderBound (supportAllowed lam) (supportRho lam))
  (hsupportRho : NegligibleOnProtectedRoles kappa supportRho)
  (hsupportDecoder : ∀ lam choice receiver,
    supportAllowed lam ((supportOT lam).decode choice receiver))
  (reduce : ∀ lam i, NandArithmetic.Circuit (supportK lam)
    (EncodedOTSupportMenu.actualInputWidth C d D lam i))
  (hcomplete : ∀ lam, cutoff≤lam → ∀ i,
    EncodedOTSupportMenu.MapComplete (supportOT lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff≤lam → ∀ i,
    EncodedOTSupportMenu.MapSound (supportOT lam).firstCircuit (reduce lam i))
  (hsupportKey : PolynomiallyBounded supportK)
  (hreduce : ∀ lam i, (reduce lam i).gates ≤
    Ag*(EncodedOTSupportMenu.actualSize C d D lam i+1)^kg*(lam+1)^jg)
  (hnativeReceiver : EncodedOriginalConditionalMenu.nativeReceiverSecurity
    kappa supportR supportK (fun lam => (supportOT lam).toOT.first))

include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
  himageResponse hdecoder hCa hCe hC hdMenu hD hrole hsupportSender hsupportRho hsupportDecoder
  hcomplete hsound hsupportKey hreduce hnativeReceiver in
/-- For every fixed inverse-polynomial advantage/mass threshold, the original
legal good-mass set is finite. Native receiver security is invoked on the
actual polynomial all-coordinate menu; every unknown cutoff is absorbed by a
finite prefix. The external NAND decision Karp interface stays explicit. -/
theorem legal_goodMass_indices_finite :
    ∃ bound : Monomial,
    ∀ (outerSender outerReceiver imageSender imageReceiver gcGap sourceGap : Nat → ℝ),
    Negligible outerSender → Negligible outerReceiver → Negligible imageSender →
    Negligible imageReceiver → Negligible gcGap → Negligible sourceGap →
    ∀ primitiveCutoff : Nat,
    (∀ N (hN : 16≤N), ActualRoleLegalIndex N → primitiveCutoff≤N →
      PrimitiveSecurity hN (originalData g image p sourceIO hcorrect N hN)
        ((image N).toCircuitOT (himage N)) bound (outerSender N) (outerReceiver N)
        (imageSender N) (imageReceiver N) (gcGap N) (sourceGap N)) →
    (goodMassIndices g image himage p sourceIO hcorrect Ca da Ce de).Finite := by
  obtain ⟨bound, programBound, heventual⟩ :=
    EncodedOriginalRecoveryEventualCombined.actual_program_polynomial_and_eventually_successful
      g image himage p sourceIO hcorrect hm hr hk hfg houterRT houterST hkey hcode hresponse hd
      hfirst hsender hsourceIO hgcIO hH hfresh himageResponse hdecoder Ca da Ce de hCa hCe
  obtain ⟨sourceBound, hsourceBound⟩ :=
    EncodedOriginalRecoveryEventualResources.original_complete_polynomial_envelope
      g image himage p sourceIO hcorrect Ca da Ce de hCa hCe hm hr hk hfg houterRT houterST
      hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
  let source := solver g image himage p sourceIO hcorrect Ca da Ce de hCa
  have hsource : ∃ b : Monomial, ∀ M (hM : 16≤M), (source M hM).measuredResource ≤ b.eval M :=
    ⟨sourceBound,hsourceBound⟩
  refine ⟨bound,fun outerSender outerReceiver imageSender imageReceiver gcGap sourceGap
    hOS hOR hIS hIR hGC hSrc primitiveCutoff hprimitive => ?_⟩
  obtain ⟨N0,h0,hmain⟩ := heventual outerSender outerReceiver imageSender imageReceiver gcGap sourceGap
    hOS hOR hIS hIR hGC hSrc
  let tail : Set Nat := {N | N ∈ goodMassIndices g image himage p sourceIO hcorrect Ca da Ce de ∧
    max N0 primitiveCutoff ≤ N}
  have hyes : ∀ M (hM : 16≤M), M ∈ tail → EncodedOTSupportMenu.SolverYes hM (source M hM) := by
    intro M hM hgood
    have hlarge : max N0 primitiveCutoff ≤ M := hgood.2
    obtain ⟨hlegal,hmass⟩ := hgood.1
    have hsec := hprimitive M hM hlegal ((le_max_right N0 primitiveCutoff).trans hlarge)
    apply EncodedOTSupportMenu.solverYes_of_original_success hM (source M hM)
    intro a hyes
    have hrun := hmain M ((le_max_left N0 primitiveCutoff).trans hlarge)
      hsec.outerSender hsec.outerReceiver hsec.imageSender hsec.imageReceiver hsec.gcIO
      hsec.sourceIO hsec.sourceCorrect hmass a hyes
    exact hrun.2
  have hdyadic : ∀ M ∈ tail, ∃ e, M=2^e := by
    intro M hM
    obtain ⟨hlegal,_⟩ := hM.1
    exact hlegal.2
  have htail : tail.Finite :=
    EncodedOriginalConditionalMenu.actualRole_sparse_source_exclusion_native
      C d D roleCutoff cutoff Ag kg jg hC hdMenu hD kappa tail hrole
      supportR supportK supportCap SupportST SupportV supportOT supportAllowed supportRho
      hsupportSender hsupportRho hsupportDecoder reduce hcomplete hsound hsupportKey hreduce
      source hsource
      (fun M hM => solver_no g image himage p sourceIO hcorrect Ca da Ce de hCa M hM)
      hyes hdyadic hnativeReceiver
  apply ((Set.finite_Iio (max N0 primitiveCutoff)).union htail).subset
  intro N hgood
  by_cases hsmall : N < max N0 primitiveCutoff
  · exact Or.inl hsmall
  · exact Or.inr ⟨hgood, Nat.le_of_not_gt hsmall⟩

end Family
end NuSeal.EncodedOriginalConditionalMain

#print axioms NuSeal.EncodedOriginalConditionalMain.extraFintype
#print axioms NuSeal.EncodedOriginalConditionalMain.PrimitiveSecurity
#print axioms NuSeal.EncodedOriginalConditionalMain.solver
#print axioms NuSeal.EncodedOriginalConditionalMain.goodMassAt
#print axioms NuSeal.EncodedOriginalConditionalMain.goodMassIndices
#print axioms NuSeal.EncodedOriginalConditionalMain.solver_no
#print axioms NuSeal.EncodedOriginalConditionalMain.legal_goodMass_indices_finite

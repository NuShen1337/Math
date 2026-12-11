import Theoretical.Transfer.Classical.EncodedClassicalOriginalConditionalMain
import Theoretical.Source.SeededSourceInterfaceClassicalMenu

/-! Thin internally seeded source-map adapter for the original classical root.
All runtime algorithms, security experiments, key widths, and success events
are imported unchanged. Only the reduction frontend sees the internal false
wire; the primitive receiver still accepts its original k-bit input, including
k = 0. Completeness and soundness apply on that seeded input only.
The original measured-resource and all-menu gate bounds remain explicit. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedClassicalOriginalConditionalMain
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedClassicalOriginalAdmissions EncodedClassicalOriginalAdmission EncodedOriginalQuantumPrograms
open EncodedOriginalPrimitiveAdmissions (ReceiverInstance)
open EncodedClassicalOriginalRecoveryAdmitted FiniteMain.Algorithms

section Family
variable {s m r k outerRT outerST keyWidth codeWidth responseWidth dWidth imageST imageResponse : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (image : ∀ N, EncodedOTPrograms.Programs (r N) (imageST N) (k N) (imageResponse N))
  (himage : ∀ N, (image N).Correct)
  (p : ∀ N, EncodedClassicalOriginalPrograms.Programs (g N) N (r N) (k N)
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
  (hH : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  (himageResponse : PolynomiallyBounded imageResponse)
  (hdecoder : PolynomiallyBounded (fun N => (image N).decoderCircuit.gates))
  (Ca da Ce de : Nat) (hCa : 0<Ca) (hCe : 0<Ce)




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
  (reduce : ∀ lam i, NandArithmetic.Circuit (supportK lam+1)
    (EncodedOTSupportMenu.actualInputWidth C d D lam i))
  (hcomplete : ∀ lam, cutoff≤lam → ∀ i,
    NuSeal.Exploration.ConstantSeededMenu.MapComplete (supportOT lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff≤lam → ∀ i,
    NuSeal.Exploration.ConstantSeededMenu.MapSound (supportOT lam).firstCircuit (reduce lam i))
  (hsupportKey : PolynomiallyBounded supportK)
  (hreduce : ∀ lam i, (reduce lam i).gates ≤
    Ag*(EncodedOTSupportMenu.actualSize C d D lam i+1)^kg*(lam+1)^jg)
  (hnativeReceiver : EncodedClassicalOriginalConditionalMenu.nativeReceiverSecurity
    kappa supportR supportK (fun lam => (supportOT lam).toOT.first))

include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh
  himageResponse hdecoder hCa hCe hC hdMenu hD hrole hsupportSender hsupportRho hsupportDecoder
  hcomplete hsound hsupportKey hreduce hnativeReceiver in
/-- For every fixed inverse-polynomial advantage/mass threshold, the original
legal good-mass set is finite. Native receiver security is invoked on the
actual polynomial all-coordinate menu; every unknown cutoff is absorbed by a
finite prefix. The external NAND decision Karp interface stays explicit. -/
theorem seeded_legal_goodMass_indices_finite :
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
  obtain ⟨bound, heventual⟩ :=
    EncodedClassicalOriginalRecoveryEventual.actual_program_eventually_returns_checked_answer
      g image himage p sourceIO hcorrect hm hr hk hfg houterRT houterST hkey hcode hresponse hd
      hfirst hsender hsourceIO hgcIO hH hfresh himageResponse hdecoder Ca da Ce de hCa hCe
  obtain ⟨sourceBound, hsourceBound⟩ :=
    EncodedClassicalOriginalRecoveryEventualResources.original_complete_polynomial_envelope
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
  have hyes : ∀ M (hM : 16≤M), M ∈ tail → EncodedOTSupportMenu.SolverYes hM (QuantumOracleBackend.fromClassical (source M hM)) := by
    intro M hM hgood
    have hlarge : max N0 primitiveCutoff ≤ M := hgood.2
    obtain ⟨hlegal,hmass⟩ := hgood.1
    have hsec := hprimitive M hM hlegal ((le_max_right N0 primitiveCutoff).trans hlarge)
    apply EncodedOTSupportMenu.solverYes_of_original_success hM (QuantumOracleBackend.fromClassical (source M hM))
    intro a hyes
    have hrun := hmain M ((le_max_left N0 primitiveCutoff).trans hlarge)
      hsec.outerSender hsec.outerReceiver hsec.imageSender hsec.imageReceiver hsec.gcIO
      hsec.sourceIO hsec.sourceCorrect hmass a hyes
    rw [QuantumOracleBackend.fromClassical_law]
    change 2/3 < ((solver g image himage p sourceIO hcorrect Ca da Ce de hCa M hM).law _).prob _
    rw [solver_law_eq]
    exact hrun
  have hdyadic : ∀ M ∈ tail, ∃ e, M=2^e := by
    intro M hM
    obtain ⟨hlegal,_⟩ := hM.1
    exact hlegal.2
  have htail : tail.Finite :=
    NuSeal.Exploration.SeededSourceInterfaceClassicalMenu.actualRole_sparse_source_exclusion_native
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
end NuSeal.EncodedClassicalOriginalConditionalMain

#print axioms NuSeal.EncodedClassicalOriginalConditionalMain.seeded_legal_goodMass_indices_finite

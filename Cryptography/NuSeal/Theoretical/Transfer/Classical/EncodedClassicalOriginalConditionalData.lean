import Theoretical.Recovery.EncodedClassicalOriginalRecoveryEventual
import Theoretical.Recovery.EncodedClassicalOriginalRecoveryEventualResources
import Theoretical.Primitives.EncodedOTSupportMenuSparse

/-! Conditional original-source exclusion at actual protected OT roles (§10.4).
The solver is the actual compiled recovery program. External PCP/Karp content
is limited to decision-preserving, matrix-only NAND maps and their gate bounds.
No complexity separation or SAT-witness algorithm is assumed. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedClassicalOriginalConditionalMain
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedClassicalOriginalAdmissions EncodedClassicalOriginalAdmission EncodedOriginalQuantumPrograms
open EncodedOriginalPrimitiveAdmissions (ReceiverInstance)
open EncodedClassicalOriginalRecoveryAdmitted FiniteMain.Algorithms

attribute [local irreducible] EncodedClassicalOriginalRecoveryComplete.compile
  EncodedOriginalRecoveryComplete.compile SourcePaddingCircuit.code UniversalNand.Code.serialize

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



/-- Exactly the complete recovery program already proved polynomial and correct. -/
def solver (N : Nat) (hN : 16≤N) :
    ClassicalOracleBackend.Primitive (EncodedOTSupportMenu.matrixWidth N)
      (EncodedOTSupportMenu.answerWidth N hN+1) :=
  let data := EncodedClassicalOriginalRecoveryData.originalData g image p sourceIO hcorrect N hN
  EncodedClassicalOriginalRecoveryComplete.compile hN data.graph data.programs data.source
    ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
    (repetitionCount (SourcePaddingCircuit.originalLength N hN) (inverseThreshold Ce de N))

/-- The actual classical solver has the same complete raw-output law as the
semantic original program, through the exact entire-record transport. -/
theorem solver_law_eq (N : Nat) (hN : 16≤N) (x : Bits (EncodedOTSupportMenu.matrixWidth N)) :
    (solver g image himage p sourceIO hcorrect Ca da Ce de hCa N hN).law x =
      (let data := originalData g image p sourceIO hcorrect N hN
       EncodedOriginalRecoveryComplete.compile hN data.graph data.programs data.source
         ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
         (repetitionCount (SourcePaddingCircuit.originalLength N hN) (inverseThreshold Ce de N))).law x := by
  let data := EncodedClassicalOriginalRecoveryData.originalData g image p sourceIO hcorrect N hN
  have hdata : data.toQuantum = originalData g image p sourceIO hcorrect N hN :=
    EncodedClassicalOriginalRecoveryData.originalData_toQuantum g image p sourceIO hcorrect N hN
  have hrun := EncodedClassicalOriginalRecoveryComplete.compile_law_eq hN data.graph data.programs data.source
    data.correct ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N)
    (inverseThreshold_pos Ca da N hCa)
    (repetitionCount (SourcePaddingCircuit.originalLength N hN) (inverseThreshold Ce de N)) x
  change (solver g image himage p sourceIO hcorrect Ca da Ce de hCa N hN).law x =
    (EncodedOriginalRecoveryComplete.compile hN data.toQuantum.graph data.toQuantum.programs data.toQuantum.source
      ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
      (repetitionCount (SourcePaddingCircuit.originalLength N hN) (inverseThreshold Ce de N))).law x at hrun
  have htransport := congrArg
    (fun d : ReceiverInstance (s N) (m N) N (r N) (k N) (image N).firstCircuit.gates
        (outerRT N) (outerST N) (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N)
        (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN) =>
      (EncodedOriginalRecoveryComplete.compile hN d.graph d.programs d.source
        ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
        (repetitionCount (SourcePaddingCircuit.originalLength N hN) (inverseThreshold Ce de N))).law x) hdata
  exact hrun.trans htransport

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
    EncodedOTSupportMenu.SolverNo hN
      (QuantumOracleBackend.fromClassical (solver g image himage p sourceIO hcorrect Ca da Ce de hCa N hN)) := by
  intro a hno
  rw [QuantumOracleBackend.fromClassical_law, solver_law_eq]
  let data := originalData g image p sourceIO hcorrect N hN
  exact EncodedOTSupportMenu.recovery_solverNo hN data.graph data.programs data.source data.correct
    ((image N).toCircuitOT (himage N)) (inverseThreshold Ca da N) (inverseThreshold_pos Ca da N hCa)
    (repetitionCount (SourcePaddingCircuit.originalLength N hN) (inverseThreshold Ce de N)) a hno

end Family
end NuSeal.EncodedClassicalOriginalConditionalMain

#print axioms NuSeal.EncodedClassicalOriginalConditionalMain.extraFintype
#print axioms NuSeal.EncodedClassicalOriginalConditionalMain.PrimitiveSecurity
#print axioms NuSeal.EncodedClassicalOriginalConditionalMain.solver
#print axioms NuSeal.EncodedClassicalOriginalConditionalMain.goodMassAt
#print axioms NuSeal.EncodedClassicalOriginalConditionalMain.goodMassIndices
#print axioms NuSeal.EncodedClassicalOriginalConditionalMain.solver_law_eq
#print axioms NuSeal.EncodedClassicalOriginalConditionalMain.solver_no

import Theoretical.Transfer.Classical.EncodedClassicalOriginalNativeMain
import Theoretical.Transfer.Encoded.EncodedOriginalNativeEvaluator

/-! Native perfect functionality closes the source evaluator interface in the
original main theorem. The source graph is the actual NAND program obtained by
zero-padding the original input, running the same native evaluator, and reading
its first output. Both that graph's polynomial resource bound and its source
correctness follow from the supplied native evaluator and perfect functionality.

The security assumptions quantify only actual polynomial classical NAND
tester families; no quantum-security premise is required. The external
matrix-only PCP/Karp decision maps, their NAND realizations and gate bounds,
and explicit public role/capacity choices remain visible hypotheses. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedClassicalOriginalNativePerfectMain
open EncodedOracleDAG FiniteRealLaw WrapperResources UniversalNand
open EncodedOriginalQuantumPrograms EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds
open EncodedOriginalPrimitiveAdmissions EncodedClassicalOriginalAdmission
open EncodedClassicalOriginalNativeOTSecurity EncodedOriginalNativeEvaluator

variable (ot : OTFamily) (io : IOFamily) (evaluator : EvaluatorFamily io)
  (sourceRole outerRole imageRole gcRole : Nat → Nat)
  (sourceInputFits : ∀ N, SourceProgramSerialization.sourceFamilyLength N ≤
    io.nativeInputs (sourceRole N))
  (sourceGateFits : ∀ N, 3+SourceProgramSerialization.sourceFamilyCapacity N ≤
    io.nativeGates (sourceRole N))
  (gcInputFits : ∀ N, EncodedClassicalOriginalNativeMain.gcInputs
    (evaluator.sourceGraph sourceRole sourceInputFits N) N
    (ot.receiverTape (imageRole N)) ≤ io.nativeInputs (gcRole N))
  (gcGateFits : ∀ N, 3+EncodedClassicalOriginalNativeMain.gcGates
    (evaluator.sourceGraph sourceRole sourceInputFits N) N
    (ot.keyWidth (imageRole N)) (ot.programs (imageRole N)).firstCircuit.gates ≤
      io.nativeGates (gcRole N))
  {dWidth : Nat → Nat}
  (adversary : ∀ N, ClassicalOracleBackend.Primitive
    (EncodedOriginalPayload.originalPublicWidth
      (evaluator.sourceGraph sourceRole sourceInputFits N) N (ot.keyWidth (outerRole N)))
    (dWidth N))
  (fresh : ∀ N, ClassicalOracleBackend.Primitive
    ((EncodedOriginalPayload.originalPublicWidth
        (evaluator.sourceGraph sourceRole sourceInputFits N) N (ot.keyWidth (outerRole N))+
      dWidth N)+
      payloadWidth (evaluator.sourceGraph sourceRole sourceInputFits N) N *
        cipherWidth (evaluator.sourceGraph sourceRole sourceInputFits N) N
          (ot.receiverTape (imageRole N)) (io.nativeCodeWidth (gcRole N))
          (ot.responseWidth (outerRole N))) 1)

/-- The original legal good-mass set for the same actual native Obf, evaluator,
and OT. The graph and local source semantics are concrete constructions. -/
def goodMassIndices (Ca da Ce de : Nat) : Set Nat :=
  EncodedClassicalOriginalNativeMain.goodMassIndices ot io sourceRole outerRole imageRole gcRole
    sourceInputFits sourceGateFits (evaluator.sourceGraph sourceRole sourceInputFits)
    gcInputFits gcGateFits adversary fresh Ca da Ce de

variable
  (hsourceRole : PolynomiallyBounded sourceRole) (houterRole : PolynomiallyBounded outerRole)
  (himageRole : PolynomiallyBounded imageRole) (hgcRole : PolynomiallyBounded gcRole)
  (hH : ClassicalOracleBackend.PolynomialFamily adversary)
  (hfresh : ClassicalOracleBackend.PolynomialFamily fresh)
  (roleCutoff : Nat)
  (hroles : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N →
    N ≤ sourceRole N ∧ N ≤ outerRole N ∧ N ≤ imageRole N ∧ N ≤ gcRole N)
  (hOT : NativeSecurity ot outerRole imageRole)
  (hsourceSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn io sourceRole)
  (hgcSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn io gcRole)
  (hPerfect : evaluator.Perfect)
  (Ca da Ce de : Nat) (hCa : 0<Ca) (hCe : 0<Ce)
  (C d D cutoff Ag kg jg : Nat) (hC : 16 ≤ C) (hdMenu : 1 ≤ d) (hD : 1 ≤ D)
  (houterUpper : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N → outerRole N ≤ N^D)
  (reduce : ∀ lam i, NandArithmetic.Circuit (ot.keyWidth lam)
    (EncodedOTSupportMenu.actualInputWidth C d D lam i))
  (hcomplete : ∀ lam, cutoff ≤ lam → ∀ i,
    EncodedOTSupportMenu.MapComplete (ot.image lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff ≤ lam → ∀ i,
    EncodedOTSupportMenu.MapSound (ot.image lam).firstCircuit (reduce lam i))
  (hreduce : ∀ lam i, (reduce lam i).gates ≤
    Ag*(EncodedOTSupportMenu.actualSize C d D lam i+1)^kg*(lam+1)^jg)

include hsourceRole houterRole himageRole hgcRole hH hfresh hroles hOT
  hsourceSecurity hgcSecurity hPerfect hCa hCe hC hdMenu hD houterUpper
  hcomplete hsound hreduce in
/-- Conditional classical iO / strong OT main theorem with native perfect evaluator
correctness. Every source/gc algorithm and evaluator graph is constructed from
the same native data. No arbitrary source interpreter, local source correctness,
six negligible-gap families, or wrapper admissions are supplied by the caller.
The conclusion is finiteness of legal good-mass indices. -/
theorem legal_goodMass_indices_finite :
    (goodMassIndices ot io evaluator sourceRole outerRole imageRole gcRole
      sourceInputFits sourceGateFits gcInputFits gcGateFits adversary fresh Ca da Ce de).Finite := by
  apply EncodedClassicalOriginalNativeMain.legal_goodMass_indices_finite
    ot io sourceRole outerRole imageRole gcRole sourceInputFits sourceGateFits
    (evaluator.sourceGraph sourceRole sourceInputFits) gcInputFits gcGateFits adversary fresh
    hsourceRole houterRole himageRole hgcRole
    (evaluator.sourceGraph_polynomial sourceRole hsourceRole sourceInputFits) hH hfresh
    roleCutoff hroles hOT hsourceSecurity hgcSecurity
    ?_ Ca da Ce de hCa hCe C d D cutoff Ag kg jg hC hdMenu hD
    houterUpper reduce hcomplete hsound hreduce
  intro N _
  simpa only [EncodedClassicalOriginalNativeMain.sourceAlgorithms] using
    evaluator.source_correct sourceRole sourceInputFits sourceGateFits hPerfect N

end NuSeal.EncodedClassicalOriginalNativePerfectMain

#print axioms NuSeal.EncodedClassicalOriginalNativePerfectMain.goodMassIndices
#print axioms NuSeal.EncodedClassicalOriginalNativePerfectMain.legal_goodMass_indices_finite

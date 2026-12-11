import Theoretical.Transfer.Classical.EncodedINDClassicalNativeFamily

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedINDClassicalNative.Family
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalQuantumPrograms
open EncodedINDClassical EncodedClassicalOriginalRecoveryData

/-- A scalar observer of the existing original semantic receiver record.
Keeping this observer explicit avoids unfolding concrete native code when an
entire-record equality is transported. -/
def quantumGoodMass {ss mm NN rr kk fgg ort ost kw cw resp : Nat}
    (hN : 16≤NN)
    (data : EncodedOriginalPrimitiveAdmissions.ReceiverInstance
      ss mm NN rr kk fgg ort ost kw cw resp 0
      (SourcePaddingCircuit.originalLength NN hN) (SourcePaddingCircuit.originalCapacity NN hN))
    {ST V : Type*} [Fintype ST] [Nonempty ST] [Fintype V]
    (imageOT : CircuitOT rr kk fgg ST V) (alpha : ℚ) : ℝ :=
  let alg := EncodedOriginalRecoverySource.algorithms hN data.graph data.programs
    data.source data.correct imageOT
  (freshContext alg.keyLaw alg.prepare).prob (PublicExtraction.Good alg.experiment alpha)

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
  {stateWidth : Nat → Nat}
  (A : ∀ N, Adversary (publicWidth obfuscate hObfuscate evaluator ot N+0)
    (ciphertextWidth obfuscate hObfuscate evaluator ot N) (stateWidth N))

/-- The exact full honest sampling law, including the point, native source
obfuscation, compiler tape, noisy inner metadata, and all outer OT tapes. -/
theorem keyLaw_fullKeyGen (N : Nat) (hN : 16≤N) :
    let data := originalData obfuscate hObfuscate evaluator ot A N hN
    let alg := Data.algorithms hN data
      ((ot.programs (otRole N)).toCircuitOT (ot.correct (otRole N)))
    (OriginalAlgorithms.fullKeyGen N hN data.graph alg.sourceIO).map
      (OriginalAlgorithms.publicProjection N hN data.graph alg.outer.first) = alg.keyLaw := by
  dsimp only
  exact OriginalAlgorithms.fullKeyGen_public N hN _ _ _

theorem goodMassAt_oriented (flip : Nat → Bool) (Ca da N : Nat) (hN : 16≤N) :
    EncodedClassicalOriginalConditionalMain.goodMassAt
      (graph obfuscate hObfuscate evaluator ot) (fun N => ot.programs (otRole N))
      (fun N => ot.correct (otRole N))
      (programs obfuscate hObfuscate evaluator ot (fun N => (A N).orientedFresh (flip N)))
      (source obfuscate hObfuscate evaluator ot) (fun N => ot.correct (otRole N)) Ca da N hN =
    let data := originalData obfuscate hObfuscate evaluator ot A N hN
    let attack := originalAttack obfuscate hObfuscate evaluator ot A N hN
    let alg := Data.algorithms hN data
      ((ot.programs (otRole N)).toCircuitOT (ot.correct (otRole N)))
    (freshContext alg.keyLaw alg.prepare).prob
      (PublicExtraction.Good (Average.experiments alg.experiment
        (encodePublic (N := N) (keyWidth := ot.keyWidth (otRole N)) data.graph)
        (encodeCipher (N := N) (r := ot.receiverTape (otRole N))
          (codeWidth := nativeCodeWidth ((configuration obfuscate hObfuscate evaluator ot).gcRole N))
          (responseWidth := ot.responseWidth (otRole N)) data.graph)
        attack (flip N)) (inverseThreshold Ca da N)) := by
  have htransport := originalData_oriented obfuscate hObfuscate evaluator ot A flip N hN
  have h := congrArg
    (fun data => quantumGoodMass hN data
      ((ot.programs (otRole N)).toCircuitOT (ot.correct (otRole N))) (inverseThreshold Ca da N))
    htransport
  exact h.trans (Data.goodMass_withIND hN
    (originalData obfuscate hObfuscate evaluator ot A N hN)
    ((ot.programs (otRole N)).toCircuitOT (ot.correct (otRole N)))
    (originalAttack obfuscate hObfuscate evaluator ot A N hN) (flip N) (inverseThreshold Ca da N))

theorem sign_at (N : Nat) (hN : 16≤N) :
    sign obfuscate hObfuscate evaluator ot A N =
    let data := originalData obfuscate hObfuscate evaluator ot A N hN
    let attack := originalAttack obfuscate hObfuscate evaluator ot A N hN
    let alg := Data.algorithms hN data
      ((ot.programs (otRole N)).toCircuitOT (ot.correct (otRole N)))
    Average.sign alg.keyLaw alg.prepare alg.experiment
      (encodePublic (N := N) (keyWidth := ot.keyWidth (otRole N)) data.graph)
      (encodeCipher (N := N) (r := ot.receiverTape (otRole N))
        (codeWidth := nativeCodeWidth ((configuration obfuscate hObfuscate evaluator ot).gcRole N))
        (responseWidth := ot.responseWidth (otRole N)) data.graph) attack := by
  simp only [sign, advantage, dite_eq_left hN, advantageAt, Data.indMean, Average.sign]

/-- Every inverse-polynomial absolute IND threshold produces the actual T2
useful mass, for the single fixed-index oriented decoder family. -/
theorem threshold_mem_goodMass (B exponent : Nat) (hB : 0<B) {N : Nat}
    (hlegal : ActualRoleLegalIndex N)
    (hadv : (inverseThreshold B exponent N : ℝ) ≤
      |advantage obfuscate hObfuscate evaluator ot A N|) :
    N ∈ EncodedClassicalOriginalInstantiatedMain.goodMassIndices
      obfuscate hObfuscate evaluator ot
      (prepare obfuscate hObfuscate evaluator ot) (fresh obfuscate hObfuscate evaluator ot A)
      (2*B) exponent B exponent := by
  refine ⟨hlegal, ?_⟩
  change (inverseThreshold B exponent N : ℝ) ≤
    EncodedClassicalOriginalConditionalMain.goodMassAt
      (graph obfuscate hObfuscate evaluator ot) (fun N => ot.programs (otRole N))
      (fun N => ot.correct (otRole N))
      (programs obfuscate hObfuscate evaluator ot
        (fun N => (A N).orientedFresh (sign obfuscate hObfuscate evaluator ot A N)))
      (source obfuscate hObfuscate evaluator ot) (fun N => ot.correct (otRole N))
      (2*B) exponent N hlegal.1
  rw [goodMassAt_oriented obfuscate hObfuscate evaluator ot A
    (sign obfuscate hObfuscate evaluator ot A) (2*B) exponent N hlegal.1,
    sign_at obfuscate hObfuscate evaluator ot A N hlegal.1]
  apply Average.useful_mass_inverseThreshold
  · exact hB
  · simpa only [advantage, dite_eq_left hlegal.1, advantageAt, Data.indMean] using hadv

end NuSeal.EncodedINDClassicalNative.Family

#print axioms NuSeal.EncodedINDClassicalNative.Family.keyLaw_fullKeyGen
#print axioms NuSeal.EncodedINDClassicalNative.Family.goodMassAt_oriented
#print axioms NuSeal.EncodedINDClassicalNative.Family.threshold_mem_goodMass

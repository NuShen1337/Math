import Theoretical.Recovery.EncodedExactRecoveryTransport

/-! Native classical exact retained-key and planted-point recovery roots.
The honest configuration precedes the attacker. Its same Perfect evaluator
supplies source functionality, and a concrete polynomial adapter invokes T4.
All original native security and external source-map assumptions remain explicit.
These events do not quantify over arbitrary merely-valid or useful keys. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
noncomputable section
namespace NuSeal.EncodedExactRecoveryClassicalMain
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedExactRecovery
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedClassicalOriginalNativeOTSecurity EncodedOriginalInstantiatedConfiguration

attribute [local irreducible] quantumAdapter classicalAdapter QuantumOracleBackend.flatCompile
  QuantumOracleBackend.Primitive.flatSequence

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)

abbrev Recoverer (N : Nat) := ClassicalOracleBackend.Primitive
  (EncodedOriginalPayload.originalPublicWidth (graph obfuscate hObfuscate evaluator ot N) N (ot.keyWidth (otRole N)))
  (retainedWidth (graph obfuscate hObfuscate evaluator ot N) N (ot.receiverTape (otRole N)))

variable (recover : ∀ N, Recoverer obfuscate hObfuscate evaluator ot N)

abbrev rawData (N : Nat) := ClassicalInstance.mk
  (graph obfuscate hObfuscate evaluator ot N) (ot.programs (otRole N)) (recover N)
  (EncodedOriginalSearchClassicalNative.sourceAlgorithms (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole
    (configuration obfuscate hObfuscate evaluator ot).sourceInputFits
    (configuration obfuscate hObfuscate evaluator ot).sourceGateFits N)
  (ot.correct (otRole N))

def originalData (N : Nat) (hN : 16≤N) :=
  (rawData obfuscate hObfuscate evaluator ot recover N).toOriginal hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])

def fullKeyGenExactSuccess (N : Nat) (hN : 16≤N) : ℝ :=
  let data := originalData obfuscate hObfuscate evaluator ot recover N hN
  exactSuccess hN data.graph (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source))
    (data.ot.toOT data.correct).first data.recover.law

def fullKeyGenPointSuccess (N : Nat) (hN : 16≤N) : ℝ :=
  let data := originalData obfuscate hObfuscate evaluator ot recover N hN
  pointSuccess hN data.graph (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source))
    (data.ot.toOT data.correct).first (retainedTail data.graph N (ot.receiverTape (otRole N))) data.recover.law

/-- Literal output equality under the same unconditioned fullKeyGen joint law. -/
theorem fullKeyGenExactSuccess_eq_joint (N : Nat) (hN : 16≤N) :
    fullKeyGenExactSuccess obfuscate hObfuscate evaluator ot recover N hN =
      let data := originalData obfuscate hObfuscate evaluator ot recover N hN
      ((OriginalAlgorithms.fullKeyGen N hN data.graph (OuterRT := Bits (ot.receiverTape (otRole N)))
        (EncodedOriginalSearchSource.typedSourceIO hN (QuantumOracleBackend.fromClassical data.source))).joint
        (fun sample => data.recover.law (EncodedOriginalPayload.encodeOriginalPublic data.graph N
          (ot.keyWidth (otRole N)) (OriginalAlgorithms.publicProjection N hN data.graph
            (data.ot.toOT data.correct).first sample)))).prob
        (fun sampleOut => sampleOut.2 = encodeRetained data.graph N (ot.receiverTape (otRole N)) sampleOut.1) := rfl

theorem exact_le_point (N : Nat) (hN : 16≤N) :
    fullKeyGenExactSuccess obfuscate hObfuscate evaluator ot recover N hN ≤
      fullKeyGenPointSuccess obfuscate hObfuscate evaluator ot recover N hN :=
  exactSuccess_le_point hN _ _ _ _

abbrev searchFamily := fun N => classicalAdapter (graph obfuscate hObfuscate evaluator ot N) N
  (ot.keyWidth (otRole N)) (retainedTail (graph obfuscate hObfuscate evaluator ot N) N
    (ot.receiverTape (otRole N))) (recover N)

/-- Functional correctness is derived from the same native Perfect premise. -/
theorem point_le_search (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16≤N) :
    fullKeyGenPointSuccess obfuscate hObfuscate evaluator ot recover N hN ≤
      EncodedOriginalSearchClassicalInstantiatedMain.fullKeyGenSuccess obfuscate hObfuscate evaluator ot
        (searchFamily obfuscate hObfuscate evaluator ot recover) N hN := by
  apply ClassicalInstance.transported_point_le (rawData obfuscate hObfuscate evaluator ot recover N) hN
    (by simp only [SourceProgramSerialization.sourceFamilyLength, dite_eq_left hN])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity, dite_eq_left hN])
  simpa only [rawData, EncodedOriginalSearchClassicalNative.sourceAlgorithms, QuantumOracleBackend.fromClassical_law, graph]
    using evaluator.source_correct
      (configuration obfuscate hObfuscate evaluator ot).sourceRole
      (configuration obfuscate hObfuscate evaluator ot).sourceInputFits
      (configuration obfuscate hObfuscate evaluator ot).sourceGateFits hPerfect N

theorem exact_le_search (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16≤N) :
    fullKeyGenExactSuccess obfuscate hObfuscate evaluator ot recover N hN ≤
      EncodedOriginalSearchClassicalInstantiatedMain.fullKeyGenSuccess obfuscate hObfuscate evaluator ot
        (searchFamily obfuscate hObfuscate evaluator ot recover) N hN :=
  (exact_le_point obfuscate hObfuscate evaluator ot recover N hN).trans
    (point_le_search obfuscate hObfuscate evaluator ot recover hPerfect N hN)

variable
  (hOT : EncodedClassicalOriginalNativeOTSecurity.NativeSecurity ot otRole otRole)
  (hsourceSecurity : EncodedClassicalOriginalNativeIOBounds.SecureOn (IOFamily.standard obfuscate hObfuscate)
    (configuration obfuscate hObfuscate evaluator ot).sourceRole)
  (hPerfect : evaluator.Perfect)
  (hrecover : ClassicalOracleBackend.PolynomialFamily recover)
  (Ce de : Nat) (hCe : 0<Ce)
  (C d cutoff Ag kg jg : Nat) (hC : 16≤C) (hdMenu : 1≤d)
  (reduce : ∀ lam i, NandArithmetic.Circuit (ot.keyWidth lam)
    (EncodedOTSupportMenu.actualInputWidth C d 1 lam i))
  (hcomplete : ∀ lam, cutoff≤lam → ∀ i,
    EncodedOTSupportMenu.MapComplete (ot.image lam).firstCircuit (reduce lam i))
  (hsound : ∀ lam, cutoff≤lam → ∀ i,
    EncodedOTSupportMenu.MapSound (ot.image lam).firstCircuit (reduce lam i))
  (hreduce : ∀ lam i, (reduce lam i).gates ≤
    Ag*(EncodedOTSupportMenu.actualSize C d 1 lam i+1)^kg*(lam+1)^jg)

include hOT hsourceSecurity hPerfect hrecover hCe hC hdMenu hcomplete hsound hreduce in
/-- Conditional average planted-point hardness on the actual full KeyGen law. -/
theorem legal_average_planted_point_indices_finite :
    {N | ∃ hlegal : ActualRoleLegalIndex N,
      (inverseThreshold Ce de N : ℝ) ≤
        fullKeyGenPointSuccess obfuscate hObfuscate evaluator ot recover N hlegal.1}.Finite := by
  have hsearch := classicalAdapter_polynomial (graph obfuscate hObfuscate evaluator ot)
    (graph_polynomial obfuscate hObfuscate evaluator ot) recover hrecover
  have hf := EncodedOriginalSearchClassicalInstantiatedMain.legal_average_fullKeyGen_search_indices_finite
    obfuscate hObfuscate evaluator ot (searchFamily obfuscate hObfuscate evaluator ot recover)
    hOT hsourceSecurity hPerfect hsearch Ce de hCe C d cutoff Ag kg jg hC hdMenu
    reduce hcomplete hsound hreduce
  apply hf.subset
  intro N hN
  obtain ⟨hlegal,hs⟩ := hN
  exact ⟨hlegal,hs.trans (point_le_search obfuscate hObfuscate evaluator ot recover hPerfect N hlegal.1)⟩

include hOT hsourceSecurity hPerfect hrecover hCe hC hdMenu hcomplete hsound hreduce in
/-- Exact finite serialized retained-key recovery has negligible average success
in the legal-index, nonuniform classical program model of the original T4. -/
theorem legal_average_exact_retained_key_indices_finite :
    {N | ∃ hlegal : ActualRoleLegalIndex N,
      (inverseThreshold Ce de N : ℝ) ≤
        fullKeyGenExactSuccess obfuscate hObfuscate evaluator ot recover N hlegal.1}.Finite := by
  have hf := legal_average_planted_point_indices_finite obfuscate hObfuscate evaluator ot recover
    hOT hsourceSecurity hPerfect hrecover Ce de hCe C d cutoff Ag kg jg hC hdMenu
    reduce hcomplete hsound hreduce
  apply hf.subset
  intro N hN
  obtain ⟨hlegal,hs⟩ := hN
  exact ⟨hlegal,hs.trans (exact_le_point obfuscate hObfuscate evaluator ot recover N hlegal.1)⟩

end NuSeal.EncodedExactRecoveryClassicalMain

#print axioms NuSeal.EncodedExactRecoveryClassicalMain.fullKeyGenExactSuccess_eq_joint
#print axioms NuSeal.EncodedExactRecoveryClassicalMain.exact_le_search
#print axioms NuSeal.EncodedExactRecoveryClassicalMain.legal_average_planted_point_indices_finite
#print axioms NuSeal.EncodedExactRecoveryClassicalMain.legal_average_exact_retained_key_indices_finite

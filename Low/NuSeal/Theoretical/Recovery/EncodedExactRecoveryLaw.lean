import Theoretical.Recovery.EncodedExactRecoveryAdapter

/-! Domination on the same complete original KeyGen joint law. Exact equality
of the retained sample is stronger than recovery of the planted point. Only
source functionality proves the honest witness valid; no shortness promise
is imposed on the attacker's purported key or on arbitrary ValidKey objects. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedExactRecovery
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalPayload hiding Bits

variable {N : Nat} (hN : 16≤N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  {keyWidth receiverTape : Nat}
  (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (Bits s))
  (first : Bool → Bits receiverTape → Bits keyWidth)

def pointSuccess (tail : Nat)
    (recover : Bits (originalPublicWidth g N keyWidth) →
      FiniteRealLaw (Bits (SourcePaddingCircuit.originalLength N hN+tail))) : ℝ :=
  ((OriginalAlgorithms.fullKeyGen N hN g (OuterRT := Bits receiverTape) sourceIO).joint
    (fun sample => recover (encodeOriginalPublic g N keyWidth
      (OriginalAlgorithms.publicProjection N hN g first sample)))).prob
    (fun sampleOut => outputPoint tail sampleOut.2 = fun i => SourceEncoding.bitToBool (sampleOut.1.1 i))

def exactSuccess
    (recover : Bits (originalPublicWidth g N keyWidth) → FiniteRealLaw (Bits (retainedWidth g N receiverTape))) : ℝ :=
  ((OriginalAlgorithms.fullKeyGen N hN g (OuterRT := Bits receiverTape) sourceIO).joint
    (fun sample => recover (encodeOriginalPublic g N keyWidth
      (OriginalAlgorithms.publicProjection N hN g first sample)))).prob
    (fun sampleOut => sampleOut.2 = encodeRetained g N receiverTape sampleOut.1)

theorem exactSuccess_le_point
    (recover : Bits (originalPublicWidth g N keyWidth) → FiniteRealLaw (Bits (retainedWidth g N receiverTape))) :
    exactSuccess hN g sourceIO first recover ≤
      pointSuccess hN g sourceIO first (retainedTail g N receiverTape) recover := by
  apply prob_mono
  intro sampleOut he
  exact exact_implies_point g N receiverTape sampleOut.1 sampleOut.2 he

theorem forwardOutput_valid (tail : Nat)
    (hSource : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run sourceIO
      (CompiledSourceRecovery.execute g))
    (sample : OriginalAlgorithms.FullSample N hN g (Bits receiverTape))
    (hs : 0 < (OriginalAlgorithms.fullKeyGen N hN g sourceIO).weight sample)
    (out : Bits (SourcePaddingCircuit.originalLength N hN+tail))
    (he : outputPoint tail out = fun i => SourceEncoding.bitToBool (sample.1 i)) :
    ConcretePublicModel.verify g N (OriginalAlgorithms.publicProjection N hN g first sample)
      (forwardOutput g N keyWidth tail (OriginalAlgorithms.publicProjection N hN g first sample) out) = true := by
  unfold forwardOutput
  rw [he]
  exact CompiledSourceRecovery.witness_valid g N sample.1 sample.2.1 sample.2.2.1
    (CompiledPublicStatementHonest.pointCode_accepts g (SourcePaddingCircuit.originalVerify N hN)
      (SourcePaddingCircuit.originalCompiler N hN) sourceIO hSource sample.1 sample.2.1
      (OriginalOuterCorrectness.fullKeyGen_source_supported N hN g sourceIO sample hs))

theorem pointSuccess_le_search (tail : Nat)
    (hSource : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run sourceIO
      (CompiledSourceRecovery.execute g))
    (recover : Bits (originalPublicWidth g N keyWidth) →
      FiniteRealLaw (Bits (SourcePaddingCircuit.originalLength N hN+tail))) :
    pointSuccess hN g sourceIO first tail recover ≤
      ((OriginalAlgorithms.fullKeyGen N hN g (OuterRT := Bits receiverTape) sourceIO).map
        (OriginalAlgorithms.publicProjection N hN g first)).kernelAcceptance
          (EncodedOriginalSearchPublicT.test g N keyWidth
            (fun x => (recover x).map (forwardOutput g N keyWidth tail (decodeOriginalPublic g N keyWidth x)))) := by
  simp only [pointSuccess, prob_joint, kernelAcceptance_eq, expect_map,
    EncodedOriginalSearchPublicT.test, EncodedOriginalSearchPublicT.typedSearch,
    testAcceptance, prob_map, decodeOriginalPublic_encode]
  apply expect_mono_on_support
  intro sample hs
  apply prob_mono
  intro out he
  exact forwardOutput_valid hN g sourceIO first tail hSource sample hs out he

theorem pointSuccess_le_quantum_search (tail : Nat)
    (hSource : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run sourceIO
      (CompiledSourceRecovery.execute g))
    (recover : QuantumOracleBackend.Primitive (originalPublicWidth g N keyWidth)
      (SourcePaddingCircuit.originalLength N hN+tail)) :
    pointSuccess hN g sourceIO first tail recover.law ≤
      ((OriginalAlgorithms.fullKeyGen N hN g (OuterRT := Bits receiverTape) sourceIO).map
        (OriginalAlgorithms.publicProjection N hN g first)).kernelAcceptance
          (EncodedOriginalSearchPublicT.test g N keyWidth (quantumAdapter g N keyWidth tail recover).law) := by
  simp only [pointSuccess, prob_joint, kernelAcceptance_eq, expect_map,
    EncodedOriginalSearchPublicT.test, EncodedOriginalSearchPublicT.typedSearch,
    quantumAdapter_law, testAcceptance, prob_map]
  apply expect_mono_on_support
  intro sample hs
  apply prob_mono
  intro out he
  exact forwardOutput_valid hN g sourceIO first tail hSource sample hs out he

theorem pointSuccess_le_classical_search (tail : Nat)
    (hSource : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run sourceIO
      (CompiledSourceRecovery.execute g))
    (recover : ClassicalOracleBackend.Primitive (originalPublicWidth g N keyWidth)
      (SourcePaddingCircuit.originalLength N hN+tail)) :
    pointSuccess hN g sourceIO first tail recover.law ≤
      ((OriginalAlgorithms.fullKeyGen N hN g (OuterRT := Bits receiverTape) sourceIO).map
        (OriginalAlgorithms.publicProjection N hN g first)).kernelAcceptance
          (EncodedOriginalSearchPublicT.test g N keyWidth (classicalAdapter g N keyWidth tail recover).law) := by
  simp only [pointSuccess, prob_joint, kernelAcceptance_eq, expect_map,
    EncodedOriginalSearchPublicT.test, EncodedOriginalSearchPublicT.typedSearch,
    classicalAdapter_law, testAcceptance, prob_map]
  apply expect_mono_on_support
  intro sample hs
  apply prob_mono
  intro out he
  exact forwardOutput_valid hN g sourceIO first tail hSource sample hs out he

end NuSeal.EncodedExactRecovery

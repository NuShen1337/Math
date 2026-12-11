import Theoretical.Primitives.EncodedReceiverChallengeOriginalRawTest
import Theoretical.Primitives.EncodedReceiverChallengeOT
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumPrograms

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! The original receiver challenge distinguisher is one actual finite gate
program. It directly uses the supplied raw source-iO program, honest OT first
code, and the accepted gcIO, H and fresh-decoder programs. -/
noncomputable section
namespace NuSeal.EncodedOriginalQuantumReceiver
open EncodedOracleDAG FiniteRealLaw InnerMatrixScheme
open EncodedOriginalPayload hiding Bits
open EncodedOriginalQuantumPrograms

variable (N : Nat) (hN : 16 ≤ N) {s m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
  (sourceIO : QuantumOracleBackend.Primitive (SourcePaddingCircuit.originalDescriptorLength N hN) s)

def implementation :=
  QuantumOracleBackend.sumImplementation
    (QuantumOracleBackend.sumImplementation
      (EncodedReceiverChallengeOriginalRawContext.implementation N hN g sourceIO)
      (EncodedReceiverChallenge.honestReceiverImplementation p.outer))
    p.implementation

/-- Equality preserves the source program on every raw descriptor input word. -/
theorem implementation_semantics (hcorrect : p.outer.Correct) :
    QuantumOracleBackend.semantics (implementation N hN g p sourceIO) =
      EncodedReceiverChallengeOriginalRawTest.semantics N hN g sourceIO
        (p.outer.toOT hcorrect) p.gcIO.law p.adversary.law p.rawDecode := by
  simp only [implementation, QuantumOracleBackend.semantics_sumImplementation,
    EncodedReceiverChallengeOriginalRawContext.implementation_semantics,
    EncodedReceiverChallenge.honestReceiverImplementation_semantics _ hcorrect,
    Programs.implementation_semantics _ hcorrect]
  rfl

def compileTest {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (j : Fin (CompiledPublicData.length g N))
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) :
    QuantumOracleBackend.Primitive keyWidth 1 :=
  QuantumOracleBackend.flatCompile (implementation N hN g p sourceIO)
    (EncodedReceiverChallengeOriginalTest.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) N hN g imageOT j a0 kappa ha hk)

/-- Literal original recipe and receiver challengeTest, including every failure
branch and the complete original public T. The typed obfuscator is induced by
actual raw source code; no semantic inverse is treated as executable code. -/
theorem compileTest_law {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (hcorrect : p.outer.Correct)
    (j : Fin (CompiledPublicData.length g N))
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) (challenge : Bits keyWidth) :
    ((compileTest N hN g p sourceIO imageOT j a0 kappa ha hk).law challenge).map (fun y => y 0) =
      ((PublicSourceReduction.recipe
        (fun point => EncodedReceiverChallengeOriginalRawContext.obfuscate N hN sourceIO
          ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point)))
        (ConcretePublicModel.publicData g N (Generated.metadata g N))
        (ConcretePublicModel.witness g N (Extra := Generated.Extra g N))).receiverExperiment
          (p.outer.toOT hcorrect).first).challengeTest j
        (PublicExtraction.test (EncodedOriginalPublicT.typedH g N p.adversary.law)
          (EncodedOriginalPublicT.experiment g N (p.outer.toOT hcorrect) imageOT p.gcIO.law p.rawDecode)
          (EncodedOriginalPublicT.probes g N (p.outer.toOT hcorrect) imageOT p.gcIO.law)
          (ConcretePublicModel.verify g N) a0 kappa) challenge := by
  rw [compileTest, QuantumOracleBackend.flatCompile_law, implementation_semantics _ _ _ _ _ hcorrect]
  exact EncodedReceiverChallengeOriginalRawTest.testOnBits_eq N hN g sourceIO
    (p.outer.toOT hcorrect) imageOT p.gcIO.law p.adversary.law p.rawDecode j a0 kappa ha hk challenge

end NuSeal.EncodedOriginalQuantumReceiver

#print axioms NuSeal.EncodedOriginalQuantumReceiver.implementation
#print axioms NuSeal.EncodedOriginalQuantumReceiver.implementation_semantics
#print axioms NuSeal.EncodedOriginalQuantumReceiver.compileTest
#print axioms NuSeal.EncodedOriginalQuantumReceiver.compileTest_law

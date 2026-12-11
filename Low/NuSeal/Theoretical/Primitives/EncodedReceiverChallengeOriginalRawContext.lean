import Theoretical.Primitives.EncodedReceiverChallengeOriginalContext
import Theoretical.Circuits.QuantumOracleBackendFlatDAG
import Theoretical.Transfer.Quantum.QuantumOracleBackendFairBits

set_option backward.isDefEq.respectTransparency false

/-! The source-iO site below executes the supplied raw descriptor program.
Its behavior on arbitrary descriptor bits is retained unchanged. The context
law uses only the actual point generator's exact legal serialized output; it
does not identify this program with a semantic inverse of serialization. -/
noncomputable section
namespace NuSeal.EncodedReceiverChallengeOriginalRawContext
open EncodedOracleDAG FiniteRealLaw InnerMatrixScheme
open EncodedReceiverChallengeOriginalContext

variable (N : Nat) (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
  (sourceIO : QuantumOracleBackend.Primitive (SourcePaddingCircuit.originalDescriptorLength N hN) s)

/-- The typed source interface is induced by running actual raw descriptor code. -/
def obfuscate (c : SourcePaddingCircuit.originalExecutable N hN) : FiniteRealLaw (Bits s) :=
  sourceIO.law c.serialize.bits

def primitiveSemantics (tapeWidth : Nat) :
    Semantics (signature (SourcePaddingCircuit.originalLength N hN)
      (SourcePaddingCircuit.originalDescriptorLength N hN) s tapeWidth)
  | .uniformPoint, _ => uniform (Bits (SourcePaddingCircuit.originalLength N hN))
  | .sourceIO, bits => sourceIO.law bits
  | .generationTape, _ => uniform (Bits tapeWidth)

def semantics : Semantics (contextSignature N hN g) :=
  primitiveSemantics N hN sourceIO (EncodedOriginalPublicGeneration.tapeWidth g N)

/-- The only three primitives are honest fair samplers and the supplied source program. -/
def implementation : QuantumOracleBackend.Implementation (contextSignature N hN g)
  | .uniformPoint => QuantumOracleBackend.fairBits (SourcePaddingCircuit.originalLength N hN)
  | .sourceIO => sourceIO
  | .generationTape => QuantumOracleBackend.fairBits (EncodedOriginalPublicGeneration.tapeWidth g N)

theorem implementation_semantics :
    QuantumOracleBackend.semantics (implementation N hN g sourceIO) = semantics N hN g sourceIO := by
  funext op args
  cases op with
  | uniformPoint => exact QuantumOracleBackend.fairBits_law _ args
  | sourceIO => rfl
  | generationTape => exact QuantumOracleBackend.fairBits_law _ args

/-- Only the exact point-generator output is needed, so malformed raw inputs
remain governed by the original source program without normalization. -/
theorem pointCodeCircuit_eval (tapeWidth : Nat)
    (point : Bits (SourcePaddingCircuit.originalLength N hN)) :
    (pointCodeCircuit N hN s tapeWidth).eval (primitiveSemantics N hN sourceIO tapeWidth) point =
      obfuscate N hN sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile
        (.point (pointEquiv (SourcePaddingCircuit.originalLength N hN) point))) := by
  rw [pointCodeCircuit, Circuit.eval_comp, Circuit.eval_ofNand, FiniteRealLaw.pure_bind,
    Circuit.eval_oracle, SourceProgramSerialization.pointGenerator_originalDescription]
  rfl

theorem pointAndCodeCircuit_law (empty : Bits 0) :
    (pointAndCodeCircuit N hN g).eval (semantics N hN g sourceIO) empty =
      (uniform (Bits (SourcePaddingCircuit.originalLength N hN))).bind (fun point =>
        (obfuscate N hN sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile
          (.point (pointEquiv (SourcePaddingCircuit.originalLength N hN) point)))).map
            (Fin.append point)) := by
  simp only [pointAndCodeCircuit, Circuit.eval_comp, Circuit.eval_oracle,
    Circuit.eval_keepInput, semantics, pointCodeCircuit_eval]
  rfl

theorem freshTapeCircuit_eval (inputWidth : Nat) (x : Bits inputWidth) :
    (freshTapeCircuit N hN g inputWidth).eval (semantics N hN g sourceIO) x =
      uniform (Bits (EncodedOriginalPublicGeneration.tapeWidth g N)) := by
  simp only [freshTapeCircuit, Circuit.eval_relabel, Circuit.eval_oracle]
  rfl

theorem circuit_law_bits (empty : Bits 0) :
    (circuit N hN g).eval (semantics N hN g sourceIO) empty =
      (uniform (Bits (SourcePaddingCircuit.originalLength N hN))).bind (fun point =>
        (obfuscate N hN sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile
          (.point (pointEquiv (SourcePaddingCircuit.originalLength N hN) point)))).bind (fun code =>
            (ConcretePublicModel.publicData g N (Generated.metadata g N) code).map
              (fun data => encodeContext g N ((code,data),
                ConcretePublicModel.witness g N
                  (pointEquiv (SourcePaddingCircuit.originalLength N hN) point) code data)))) := by
  apply eq_of_expect_eq
  intro test
  simp only [circuit, Circuit.eval_comp, pointAndCodeCircuit_law, Circuit.eval_keepInput,
    freshTapeCircuit_eval, Circuit.eval_ofNand, expect_bind, expect_map, expect_pure]
  apply expect_congr
  intro point
  apply expect_congr
  intro code
  simpa only [expect_map, rawBits] using
    congrArg (fun law => law.expect test) (generationCircuit_law g N point code)

/-- Every original point, source output, compiler/M tape and witness branch is retained. -/
theorem context_law (empty : Bits 0) :
    (circuit N hN g).eval (semantics N hN g sourceIO) empty =
      (PublicSourceReduction.recipe
        (fun point => obfuscate N hN sourceIO
          ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point)))
        (ConcretePublicModel.publicData g N (Generated.metadata g N))
        (ConcretePublicModel.witness g N (Extra := Generated.Extra g N))).context.map
          (encodeContext g N) := by
  rw [circuit_law_bits]
  apply eq_of_expect_eq
  intro test
  have h := congrArg (fun law => law.expect (fun point =>
    (obfuscate N hN sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point))).expect
      (fun code => (ConcretePublicModel.publicData g N (Generated.metadata g N) code).expect
        (fun data => test (encodeContext g N
          ((code,data), ConcretePublicModel.witness g N point code data))))))
    (point_uniform (SourcePaddingCircuit.originalLength N hN))
  simpa only [PublicSourceReduction.recipe, HonestKeyGen.Recipe.context,
    expect_bind, expect_map] using h

/-- Forgetting the unused outer tape is an exact pushforward of full original KeyGen. -/
theorem fullKeyGen_context_law {OuterRT : Type*} [Fintype OuterRT] [Nonempty OuterRT]
    (empty : Bits 0) :
    (circuit N hN g).eval (semantics N hN g sourceIO) empty =
      (OriginalAlgorithms.fullKeyGen N hN g (OuterRT := OuterRT) (obfuscate N hN sourceIO)).map
        (fullSampleContext N hN g) := by
  rw [context_law]
  apply eq_of_expect_eq
  intro test
  simp only [PublicSourceReduction.recipe, HonestKeyGen.Recipe.context,
    OriginalAlgorithms.fullKeyGen, fullSampleContext, expect_map, expect_bind,
    expect_const, ConcretePublicModel.publicData, CompiledPublicData.publicData,
    Generated.metadata, InnerMatrixScheme.publicKeyLaw, InnerMatrixScheme.fullKeyLaw,
    expect_joint, ConcretePublicModel.witness, Generated.publish]

end NuSeal.EncodedReceiverChallengeOriginalRawContext

#print axioms NuSeal.EncodedReceiverChallengeOriginalRawContext.obfuscate
#print axioms NuSeal.EncodedReceiverChallengeOriginalRawContext.primitiveSemantics
#print axioms NuSeal.EncodedReceiverChallengeOriginalRawContext.semantics
#print axioms NuSeal.EncodedReceiverChallengeOriginalRawContext.implementation
#print axioms NuSeal.EncodedReceiverChallengeOriginalRawContext.implementation_semantics
#print axioms NuSeal.EncodedReceiverChallengeOriginalRawContext.pointCodeCircuit_eval
#print axioms NuSeal.EncodedReceiverChallengeOriginalRawContext.pointAndCodeCircuit_law
#print axioms NuSeal.EncodedReceiverChallengeOriginalRawContext.freshTapeCircuit_eval
#print axioms NuSeal.EncodedReceiverChallengeOriginalRawContext.circuit_law_bits
#print axioms NuSeal.EncodedReceiverChallengeOriginalRawContext.context_law
#print axioms NuSeal.EncodedReceiverChallengeOriginalRawContext.fullKeyGen_context_law

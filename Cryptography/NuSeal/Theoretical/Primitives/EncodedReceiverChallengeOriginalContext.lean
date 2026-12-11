import Theoretical.Primitives.EncodedReceiverChallengeOriginalContextGeneration

set_option backward.isDefEq.respectTransparency false

/-! # The exact original honest receiver context as a finite bit oracle DAG

The input is empty. One uniform point draw is retained while the actual point
serialization circuit invokes source-iO. One full fair generation tape then
feeds the actual Comp/M-public-generation and Fwd circuits. Only the original
public prefix and private witness are emitted. No pointCode, publicData, Fwd,
or whole context sampler occurs in the primitive signature.
-/
noncomputable section
namespace NuSeal.EncodedReceiverChallengeOriginalContext
open EncodedOracleDAG FiniteRealLaw InnerMatrixScheme

variable (N : Nat) (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)

def contextSignature : Signature :=
  signature (SourcePaddingCircuit.originalLength N hN)
    (SourcePaddingCircuit.originalDescriptorLength N hN) s
    (EncodedOriginalPublicGeneration.tapeWidth g N)

def pointAndCodeCircuit : Circuit (contextSignature N hN g) 0
    (SourcePaddingCircuit.originalLength N hN+s) :=
  (Circuit.oracle (σ := contextSignature N hN g) .uniformPoint).comp
    (pointCodeCircuit N hN s (EncodedOriginalPublicGeneration.tapeWidth g N)).keepInput

def freshTapeCircuit (inputWidth : Nat) : Circuit (contextSignature N hN g) inputWidth
    (EncodedOriginalPublicGeneration.tapeWidth g N) :=
  (Circuit.oracle (σ := contextSignature N hN g) .generationTape).relabel Fin.elim0

/-- A closed fixed graph, selected before all point/code/tape outcomes. -/
def circuit : Circuit (contextSignature N hN g) 0 (outputWidth g N) :=
  ((pointAndCodeCircuit N hN g).comp
    (freshTapeCircuit N hN g (SourcePaddingCircuit.originalLength N hN+s)).keepInput).comp
      (Circuit.ofNand (generationCircuit g N))

def semantics
    (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (Bits s)) :
    Semantics (contextSignature N hN g) :=
  primitiveSemantics N hN (EncodedOriginalPublicGeneration.tapeWidth g N) sourceIO

variable (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (Bits s))

theorem pointAndCodeCircuit_law (empty : Bits 0) :
    (pointAndCodeCircuit N hN g).eval (semantics N hN g sourceIO) empty =
      (uniform (Bits (SourcePaddingCircuit.originalLength N hN))).bind (fun point =>
        (sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile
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

/-- Bit-level sampling law before transport of the uniform point representation. -/
theorem circuit_law_bits (empty : Bits 0) :
    (circuit N hN g).eval (semantics N hN g sourceIO) empty =
      (uniform (Bits (SourcePaddingCircuit.originalLength N hN))).bind (fun point =>
        (sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile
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

/-- Literal original recipe.context, with every original compiler/M tape and
all public/witness correlation. There is no witness-validity conditioning. -/
theorem context_law (empty : Bits 0) :
    (circuit N hN g).eval (semantics N hN g sourceIO) empty =
      (PublicSourceReduction.recipe
        (fun point => sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point)))
        (ConcretePublicModel.publicData g N (Generated.metadata g N))
        (ConcretePublicModel.witness g N (Extra := Generated.Extra g N))).context.map
          (encodeContext g N) := by
  rw [circuit_law_bits]
  apply eq_of_expect_eq
  intro test
  have h := congrArg (fun law => law.expect (fun point =>
    (sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point))).expect
      (fun code => (ConcretePublicModel.publicData g N (Generated.metadata g N) code).expect
        (fun data => test (encodeContext g N
          ((code,data), ConcretePublicModel.witness g N point code data))))))
    (point_uniform (SourcePaddingCircuit.originalLength N hN))
  simpa only [PublicSourceReduction.recipe, HonestKeyGen.Recipe.context,
    expect_bind, expect_map] using h

/-- The same pre-OT output projected from every full original KeyGen branch. -/
def fullSampleContext {OuterRT : Type*}
    (sample : OriginalAlgorithms.FullSample N hN g OuterRT) : Bits (outputWidth g N) :=
  encodeContext g N
    ((sample.2.1, sample.2.2.1,
      Generated.publish g N sample.2.1 (sample.2.2.1,sample.2.2.2.1)),
      CompiledSourceRecovery.witness g N sample.1 sample.2.1 sample.2.2.1)

/-- Full original outer tapes can be forgotten without changing any context
correlation or deleting a failure branch. -/
theorem fullKeyGen_context_law {OuterRT : Type*} [Fintype OuterRT] [Nonempty OuterRT]
    (empty : Bits 0) :
    (circuit N hN g).eval (semantics N hN g sourceIO) empty =
      (OriginalAlgorithms.fullKeyGen N hN g (OuterRT := OuterRT) sourceIO).map
        (fullSampleContext N hN g) := by
  rw [context_law]
  apply eq_of_expect_eq
  intro test
  simp only [PublicSourceReduction.recipe, HonestKeyGen.Recipe.context,
    OriginalAlgorithms.fullKeyGen, fullSampleContext, expect_map, expect_bind,
    expect_const, ConcretePublicModel.publicData, CompiledPublicData.publicData,
    Generated.metadata, InnerMatrixScheme.publicKeyLaw, InnerMatrixScheme.fullKeyLaw,
    expect_joint, ConcretePublicModel.witness, Generated.publish]

/-- Exactly three primitive sites: point randomness, accepted source-iO, and
complete fair compiler/M randomness. All remaining operations are NAND gates. -/
theorem circuit_calls : (circuit N hN g).program.calls = 3 := by
  simp [circuit, pointAndCodeCircuit, freshTapeCircuit, pointCodeCircuit,
    Circuit.keepInput, Circuit.ofNand]

theorem circuit_constants : (circuit N hN g).program.constants = 3 := by
  simp [circuit, pointAndCodeCircuit, freshTapeCircuit, pointCodeCircuit,
    Circuit.keepInput, Circuit.ofNand]

/-- The graph counts the actual point generator, public generation, and Fwd. -/
theorem circuit_gates : (circuit N hN g).program.gates =
    (SourceProgramSerialization.pointGenerator (SourcePaddingCircuit.originalLength N hN)
      (SourcePaddingCircuit.originalCapacity N hN)
      ⟨0, SourceProgramSerialization.originalLength_pos N hN⟩).gates+
    ((EncodedOriginalPublicGeneration.sourceIOCircuit g N).gates+
      (CompilerFwdCircuit.witnessCircuit g N).gates) := by
  simp [circuit, pointAndCodeCircuit, freshTapeCircuit, pointCodeCircuit,
    Circuit.keepInput, Circuit.ofNand]
  change _ + (generationCircuit g N).gates = _
  rw [generationCircuit_gates]
  rfl

theorem circuit_oracleCost (price : (contextSignature N hN g).Op → Nat) :
    (circuit N hN g).program.oracleCost price =
      price .uniformPoint+price .sourceIO+price .generationTape := by
  simp [circuit, pointAndCodeCircuit, freshTapeCircuit, pointCodeCircuit,
    Circuit.keepInput, Circuit.ofNand]

end NuSeal.EncodedReceiverChallengeOriginalContext

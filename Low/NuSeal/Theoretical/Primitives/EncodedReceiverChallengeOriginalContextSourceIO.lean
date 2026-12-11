import Theoretical.Source.SourceProgramSerializationPointMachine
import Theoretical.Source.SourceProgramSerializationProgramMachineOriginal
import Theoretical.Circuits.EncodedOracleDAGPrimitives
import Theoretical.Circuits.EncodedOracleDAGWiring

/-! # Exact serialized interface to the accepted original source-iO primitive

The circuit passes ordinary descriptor bits. The semantics below merely gives
the accepted typed source-iO primitive its literal serialized interface. The
serialization is injective, so this adds no correctness or cryptographic
assumption. Invalid descriptors have a fixed harmless output; the actual point
generator always supplies the exact legal original compiled point program.
-/
noncomputable section
set_option maxHeartbeats 2000000
namespace NuSeal.EncodedReceiverChallengeOriginalContext
open EncodedOracleDAG FiniteRealLaw UniversalNand SourceEncoding

theorem oneHot_injective (w : Nat) : Function.Injective (@oneHot w) := by
  intro i j h
  have hi := congrFun h i
  simpa only [oneHot, decide_true, true_eq_decide_iff] using hi

/-- Distinct legal programs cannot have the same serialized primitive input. -/
theorem serializeBits_injective (n t : Nat) :
    Function.Injective (fun c : UniversalNand.Code n t => c.serialize.bits) := by
  intro c d h
  have hd : c.serialize = d.serialize := by
    simpa only [Descriptor.ofBits_bits] using congrArg Descriptor.ofBits h
  have hg : c.gate = d.gate := by
    funext j
    apply Prod.ext
    · apply Fin.ext
      have hl := congrArg (fun e : Descriptor n t => e.left j) hd
      have he := oneHot_injective (wireCount n t) hl
      exact congrArg (fun i : Fin (wireCount n t) => i.val) he
    · apply Fin.ext
      have hr := congrArg (fun e : Descriptor n t => e.right j) hd
      have he := oneHot_injective (wireCount n t) hr
      exact congrArg (fun i : Fin (wireCount n t) => i.val) he
  have ho : c.output = d.output :=
    oneHot_injective _ (congrArg Descriptor.output hd)
  cases c
  cases d
  cases hg
  cases ho
  rfl

/-- This definition belongs only to primitive semantics, never to the DAG's
classical controller. Legal inputs invoke precisely the original primitive. -/
def serializedSourceIO {n t s : Nat}
    (sourceIO : UniversalNand.Code n t → FiniteRealLaw (Bits s))
    (bits : Bits (descriptionBits n t)) : FiniteRealLaw (Bits s) := by
  classical
  exact if h : ∃ c : UniversalNand.Code n t, c.serialize.bits = bits then
    sourceIO h.choose
  else pure (fun _ => false)

@[simp] theorem serializedSourceIO_serialize {n t s : Nat}
    (sourceIO : UniversalNand.Code n t → FiniteRealLaw (Bits s))
    (c : UniversalNand.Code n t) :
    serializedSourceIO sourceIO c.serialize.bits = sourceIO c := by
  unfold serializedSourceIO
  have h : ∃ d : UniversalNand.Code n t, d.serialize.bits = c.serialize.bits := ⟨c,rfl⟩
  rw [dite_eq_left h]
  exact congrArg sourceIO (serializeBits_injective n t h.choose_spec)

def pointEquiv (ell : Nat) : Bits ell ≃ BinaryWord ell where
  toFun := fun p i => boolToBit (p i)
  invFun := fun p i => bitToBool (p i)
  left_inv := by intro p; funext i; exact bitToBool_boolToBit (p i)
  right_inv := by intro p; funext i; exact boolToBit_bitToBool (p i)

theorem point_uniform (ell : Nat) :
    (uniform (Bits ell)).map (pointEquiv ell) = uniform (BinaryWord ell) :=
  uniform_map_equiv (pointEquiv ell)

set_option backward.isDefEq.respectTransparency false in
inductive Primitive where
  | uniformPoint | sourceIO | generationTape
  deriving DecidableEq, Fintype

def signature (ell descriptionWidth codeWidth tapeWidth : Nat) : Signature where
  Op := Primitive
  finite := inferInstance
  inputArity | .uniformPoint => 0 | .sourceIO => descriptionWidth | .generationTape => 0
  outputArity | .uniformPoint => ell | .sourceIO => codeWidth | .generationTape => tapeWidth

def primitiveSemantics (N : Nat) (hN : 16 ≤ N) {s : Nat} (tapeWidth : Nat)
    (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (Bits s)) :
    Semantics (signature (SourcePaddingCircuit.originalLength N hN)
      (SourcePaddingCircuit.originalDescriptorLength N hN) s tapeWidth)
  | .uniformPoint, _ => uniform (Bits (SourcePaddingCircuit.originalLength N hN))
  | .sourceIO, bits => serializedSourceIO sourceIO bits
  | .generationTape, _ => uniform (Bits tapeWidth)

/-- One actual point-description DAG followed by one actual source-iO site. -/
def pointCodeCircuit (N : Nat) (hN : 16 ≤ N) (s tapeWidth : Nat) :
    Circuit (signature (SourcePaddingCircuit.originalLength N hN)
      (SourcePaddingCircuit.originalDescriptorLength N hN) s tapeWidth)
      (SourcePaddingCircuit.originalLength N hN) s :=
  (Circuit.ofNand (SourceProgramSerialization.pointGenerator
    (SourcePaddingCircuit.originalLength N hN) (SourcePaddingCircuit.originalCapacity N hN)
    ⟨0, SourceProgramSerialization.originalLength_pos N hN⟩)).comp
      (Circuit.oracle (σ := signature (SourcePaddingCircuit.originalLength N hN)
        (SourcePaddingCircuit.originalDescriptorLength N hN) s tapeWidth) .sourceIO)

set_option backward.isDefEq.respectTransparency false in
/-- No assumed pointCode law: the point description is computed bit by bit. -/
theorem pointCodeCircuit_eval (N : Nat) (hN : 16 ≤ N) {s : Nat} (tapeWidth : Nat)
    (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (Bits s))
    (point : Bits (SourcePaddingCircuit.originalLength N hN)) :
    (pointCodeCircuit N hN s tapeWidth).eval (primitiveSemantics N hN tapeWidth sourceIO) point =
      sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile
        (.point (pointEquiv (SourcePaddingCircuit.originalLength N hN) point))) := by
  rw [pointCodeCircuit, Circuit.eval_comp, Circuit.eval_ofNand, FiniteRealLaw.pure_bind,
    Circuit.eval_oracle, SourceProgramSerialization.pointGenerator_originalDescription]
  exact serializedSourceIO_serialize sourceIO
    ((SourcePaddingCircuit.originalCompiler N hN).compile
      (.point (pointEquiv (SourcePaddingCircuit.originalLength N hN) point)))

end NuSeal.EncodedReceiverChallengeOriginalContext

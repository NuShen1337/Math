import Theoretical.Encryption.Encoded.EncodedOriginalPayloadPublic
import Theoretical.Primitives.EncodedKEEncryptionConcrete
import Theoretical.Compiler.CompilerCompTM2Statement

set_option backward.isDefEq.respectTransparency false

/-!
# Original public bits to the common and query oracle's runtime extras

The NAND graph reads the source descriptor and full compiler tape from the
original encoded public sample. It computes the actual padded KE statement
once, then shares its wires between the two known-input templates. The outer
OT keys, complete public sample (including the separate M key), and prepared
adversary description are retained by fixed wire selections. No statement,
public sample, or description is baked into the graph.
-/
noncomputable section
namespace NuSeal.EncodedOriginalPublicPreprocessing
open NandArithmetic EncodedOriginalPayload CompilerCompCircuit CompilerCompAssembly InnerMatrixScheme

set_option maxHeartbeats 600000

attribute [local irreducible] statementCircuit commonCompiledCircuit
  CompiledPublicStatement.statement

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m)
  (N payloadLength keyWidth dWidth : Nat)

def contextWidth : Nat := originalPublicWidth g N keyWidth+dWidth
def keyBits : Nat := CompiledPublicData.length g N*keyWidth
def known : Nat := KE.knownCount (CompiledPublicStatement.fixedKappa g N payloadLength)
  (CompiledPublicData.length g N)
def outputWidth : Nat := keyBits g N keyWidth+
  (known g N payloadLength+(known g N payloadLength+contextWidth g N keyWidth dWidth))

/-- Only the existing code and original full compiler tape are selected. -/
def compilerInputWire : Fin (commonInputLength g N) → Fin (contextWidth g N keyWidth dWidth) :=
  Fin.addCases
    (fun i : Fin s => (i.castAdd (CompiledPublicData.tapeLength g N+
      (publicWidth (Generated.config g N)+keyBits g N keyWidth))).castAdd dWidth)
    (fun i : Fin (CompiledPublicData.tapeLength g N) =>
      ((i.castAdd (publicWidth (Generated.config g N)+keyBits g N keyWidth)).natAdd s).castAdd dWidth)

@[simp] theorem compilerInputWire_encode (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :
    encodePublicDescription g N keyWidth p d ∘ compilerInputWire g N keyWidth dWidth =
      Fin.append p.1.1 p.1.2.1 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [compilerInputWire, encodePublicDescription, encodeOriginalPublic,
      keyBits, CompiledPublicData.tapeLength, commonProgram]

/-- The same selector before a prepared description is appended. -/
def originalCompilerInputWire : Fin (commonInputLength g N) → Fin (originalPublicWidth g N keyWidth) :=
  compilerInputWire g N keyWidth 0

@[simp] theorem originalCompilerInputWire_encode (p : OriginalPublic g N keyWidth) :
    encodeOriginalPublic g N keyWidth p ∘ originalCompilerInputWire g N keyWidth =
      Fin.append p.1.1 p.1.2.1 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [originalCompilerInputWire, compilerInputWire, encodeOriginalPublic,
      keyBits, CompiledPublicData.tapeLength, commonProgram]

/-- Outer OT first messages are ordinary bits in the original public sample. -/
def keySourceWire : Fin (keyBits g N keyWidth) → Fin (contextWidth g N keyWidth dWidth) :=
  fun i => (((i.natAdd (publicWidth (Generated.config g N))).natAdd
    (CompiledPublicData.tapeLength g N)).natAdd s).castAdd dWidth

@[simp] theorem keySourceWire_encode (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :
    encodePublicDescription g N keyWidth p d ∘ keySourceWire g N keyWidth dWidth =
      flattenBlocks p.2 := by
  funext i
  simp [keySourceWire, encodePublicDescription, encodeOriginalPublic]

def workWidth (κ context : Nat) : Nat := 2+(κ+context)
def constantWire (κ context : Nat) (b : Bool) : Fin (workWidth κ context) :=
  (if b then (1 : Fin 2) else 0).castAdd (κ+context)
def statementWire (κ context : Nat) (i : Fin κ) : Fin (workWidth κ context) :=
  (i.castAdd context).natAdd 2
def contextWire (κ context : Nat) (i : Fin context) : Fin (workWidth κ context) :=
  (i.natAdd κ).natAdd 2

/-- Statement pins are shared; message and zero probe pins use synthesized
constants. This uses precisely KE's existing known-input layout. -/
def knownWire (κ L context : Nat) (b : Bool) :
    Fin (KE.knownCount κ L) → Fin (workWidth κ context) :=
  Fin.addCases (statementWire κ context)
    (Fin.cons (constantWire κ context b) (fun _ => constantWire κ context false))

def workBits {κ context : Nat} (ξ : Bits κ) (x : Bits context) : Bits (workWidth κ context) :=
  Fin.append (fun i : Fin 2 => i.val == 1) (Fin.append ξ x)

@[simp] theorem workBits_constant {κ context : Nat} (ξ : Bits κ) (x : Bits context) (b : Bool) :
    workBits ξ x (constantWire κ context b) = b := by
  cases b <;> simp [workBits, constantWire]

@[simp] theorem workBits_statement {κ context : Nat} (ξ : Bits κ) (x : Bits context) (i : Fin κ) :
    workBits ξ x (statementWire κ context i) = ξ i := by
  simp [workBits, statementWire]

@[simp] theorem workBits_context {κ context : Nat} (ξ : Bits κ) (x : Bits context) (i : Fin context) :
    workBits ξ x (contextWire κ context i) = x i := by
  simp [workBits, contextWire]

theorem knownWire_eval {κ L context : Nat} (ξ : Bits κ) (x : Bits context) (b : Bool) :
    workBits ξ x ∘ knownWire κ L context b = KE.queryKnownInput ξ (.inl b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [knownWire, KE.queryKnownInput, KE.knownInput]
  · refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [knownWire, KE.queryKnownInput, KE.knownInput]

/-- Prove the four-block wiring law at abstract sizes, before substituting
the large compiler dimensions. -/
theorem workBits_output {κ L context keySize : Nat} (ξ : Bits κ) (x : Bits context)
    (keyWire : Fin keySize → Fin context) :
    workBits ξ x ∘ Fin.append (contextWire κ context ∘ keyWire)
      (Fin.append (knownWire κ L context false)
        (Fin.append (knownWire κ L context true) (contextWire κ context))) =
      Fin.append (x ∘ keyWire)
        (Fin.append (KE.queryKnownInput ξ (.inl false))
          (Fin.append (KE.queryKnownInput ξ (.inl true)) x)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.append_left]
    exact workBits_context ξ x (keyWire j)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Function.comp_apply, Fin.append_right, Fin.append_left]
      exact congrFun (knownWire_eval ξ x false) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Function.comp_apply, Fin.append_right, Fin.append_left]
        exact congrFun (knownWire_eval ξ x true) j
      · simp only [Function.comp_apply, Fin.append_right]
        exact workBits_context ξ x j

/-- One physical execution of Comp, plus three NAND gates for shared constants. -/
def workCircuit : Circuit (contextWidth g N keyWidth dWidth)
    (workWidth (CompiledPublicStatement.fixedKappa g N payloadLength)
      (contextWidth g N keyWidth dWidth)) :=
  (KESelectorCircuit.constants
    (compilerInputWire g N keyWidth dWidth (commonSeed g N))).fanout
    (((statementCircuit g N payloadLength).relabel (compilerInputWire g N keyWidth dWidth)).fanout
      (Circuit.select id))

theorem workCircuit_eval (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :
    (workCircuit g N payloadLength keyWidth dWidth).eval
      (encodePublicDescription g N keyWidth p d) =
        workBits (ConcretePublicModel.statement g N payloadLength p)
          (encodePublicDescription g N keyWidth p d) := by
  rw [workCircuit, Circuit.eval_fanout, KESelectorCircuit.constants_eval,
    Circuit.eval_fanout, Circuit.eval_relabel, compilerInputWire_encode,
    statementCircuit_eval, Circuit.eval_select]
  rfl

def outputWire : Fin (outputWidth g N payloadLength keyWidth dWidth) →
    Fin (workWidth (CompiledPublicStatement.fixedKappa g N payloadLength)
      (contextWidth g N keyWidth dWidth)) :=
  let κ := CompiledPublicStatement.fixedKappa g N payloadLength
  let c := contextWidth g N keyWidth dWidth
  Fin.append (contextWire κ c ∘ keySourceWire g N keyWidth dWidth)
    (Fin.append (knownWire κ (CompiledPublicData.length g N) c false)
      (Fin.append (knownWire κ (CompiledPublicData.length g N) c true) (contextWire κ c)))

/-- The exact extras layout consumed by both common and query controllers. -/
def circuit : Circuit (contextWidth g N keyWidth dWidth)
    (outputWidth g N payloadLength keyWidth dWidth) :=
  (workCircuit g N payloadLength keyWidth dWidth).mapOutput
    (outputWire g N payloadLength keyWidth dWidth)

def encodeExtras (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :
    Bits (outputWidth g N payloadLength keyWidth dWidth) :=
  Fin.append (flattenBlocks p.2)
    (Fin.append (KE.queryKnownInput (ConcretePublicModel.statement g N payloadLength p) (.inl false))
      (Fin.append (KE.queryKnownInput (ConcretePublicModel.statement g N payloadLength p) (.inl true))
        (encodePublicDescription g N keyWidth p d)))

/-- All typed public samples and prepared descriptions, without honesty,
canonical-key, or externally cached statement assumptions. -/
theorem circuit_eval (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :
    (circuit g N payloadLength keyWidth dWidth).eval
      (encodePublicDescription g N keyWidth p d) =
        encodeExtras g N payloadLength keyWidth dWidth p d := by
  rw [circuit, Circuit.eval_mapOutput, workCircuit_eval]
  have h := workBits_output (L := CompiledPublicData.length g N)
    (ConcretePublicModel.statement g N payloadLength p)
    (encodePublicDescription g N keyWidth p d) (keySourceWire g N keyWidth dWidth)
  rw [keySourceWire_encode] at h
  exact h

/-- Neither the retained context nor duplicating the statement outputs adds
gates. The entire source-to-statement computation occurs exactly once. -/
@[simp] theorem circuit_gates : (circuit g N payloadLength keyWidth dWidth).gates =
    6+(commonCompiledCircuit g N).gates := by
  simp [circuit, workCircuit]
  omega

def gateBound : Nat := 3+statementGateBound g N

theorem circuit_gates_le : (circuit g N payloadLength keyWidth dWidth).gates ≤ gateBound g N := by
  rw [circuit_gates]
  have h := commonCompiledCircuit_gates_le g N
  unfold gateBound statementGateBound
  omega

end NuSeal.EncodedOriginalPublicPreprocessing

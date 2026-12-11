import Theoretical.Circuits.KERelationCircuitMod
import Theoretical.Transfer.Encoded.EncodedCommonOracleEmbedding
import Theoretical.Circuits.EncodedOracleDAGPrimitives
import Theoretical.Circuits.EncodedOracleDAGWiring
import Theoretical.Circuits.KESelectorCircuit
import Theoretical.Circuits.OracleRoutingCircuit

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! New reconstructed runtime controller interface. The context input is the
complete encoded public P followed by the classical description d. A fresh
Prep/Eval primitive consumes that context and the runtime ciphertext vector,
returns a measured bit, and discards its fresh private state. No quantum state
is represented by a bit wire or cloned between invocations. -/
namespace NuSeal.EncodedCommonOracle
open EncodedOracleDAG FiniteRealLaw

inductive Backend where
  | freshPrepEval | fairBit | payloadTape | menuTape
  deriving DecidableEq, Fintype

def backendSignature (L k w contextWidth tapeWidth : Nat) : Signature where
  Op := Backend
  finite := inferInstance
  inputArity | .freshPrepEval => contextWidth+L*w | _ => 0
  outputArity | .freshPrepEval => 1 | .fairBit => 1 | .payloadTape => tapeWidth | .menuTape => k

noncomputable def backendSemantics {L k w contextWidth tapeWidth : Nat}
    (decode : Bits contextWidth → (Fin L → Bits w) → FiniteRealLaw Bool) :
    Semantics (backendSignature L k w contextWidth tapeWidth)
  | .freshPrepEval, x => (decode (fun i => x (i.castAdd (L*w)))
      (fun i j => x ((finProdFinEquiv (i,j)).natAdd contextWidth))).map (fun b _ => b)
  | .fairBit, _ => (uniform Bool).map (fun b _ => b)
  | .payloadTape, _ => uniform (Bits tapeWidth)
  | .menuTape, _ => uniform (Bits k)

abbrev signature (σ : Signature) (L k w contextWidth tapeWidth : Nat) :=
  sumSignature σ (backendSignature L k w contextWidth tapeWidth)

def callAlways {σ : Signature} {n : Nat} (op : σ.Op)
    (bundle : Fin (σ.inputArity op) → Fin n) : Circuit σ n (σ.outputArity op) :=
  (Circuit.oracle op).relabel bundle
@[simp] theorem callAlways_eval {σ : Signature} {n : Nat} (sem : Semantics σ)
    (op : σ.Op) (bundle : Fin (σ.inputArity op) → Fin n) (x : Bits n) :
    (callAlways op bundle).eval sem x = sem op (x ∘ bundle) := by
  rw [callAlways,Circuit.eval_relabel,Circuit.eval_oracle]
@[simp] theorem callAlways_oracleCost {σ : Signature} {n : Nat} (price : σ.Op → Nat)
    (op : σ.Op) (bundle : Fin (σ.inputArity op) → Fin n) :
    (callAlways op bundle).program.oracleCost price = price op := by simp [callAlways]

abbrev extras (keyBits known contextWidth : Nat) := keyBits+(known+(known+contextWidth))
abbrev inputs (L k w keyBits known contextWidth : Nat) :=
  OracleRoutingCircuit.inputs L k w+extras keyBits known contextWidth

def rawSlot (L k w keyBits known contextWidth : Nat) (i : Fin (OracleRoutingCircuit.inputs L k w)) :
    Fin (inputs L k w keyBits known contextWidth) := i.castAdd _
def keySlot (L k w keyBits known contextWidth : Nat) (i : Fin keyBits) :
    Fin (inputs L k w keyBits known contextWidth) :=
  (i.castAdd (known+(known+contextWidth))).natAdd (OracleRoutingCircuit.inputs L k w)
def knownLeftSlot (L k w keyBits known contextWidth : Nat) (i : Fin known) :
    Fin (inputs L k w keyBits known contextWidth) :=
  ((i.castAdd (known+contextWidth)).natAdd keyBits).natAdd (OracleRoutingCircuit.inputs L k w)
def knownRightSlot (L k w keyBits known contextWidth : Nat) (i : Fin known) :
    Fin (inputs L k w keyBits known contextWidth) :=
  (((i.castAdd contextWidth).natAdd known).natAdd keyBits).natAdd (OracleRoutingCircuit.inputs L k w)
def contextSlot (L k w keyBits known contextWidth : Nat) (i : Fin contextWidth) :
    Fin (inputs L k w keyBits known contextWidth) :=
  (((i.natAdd known).natAdd known).natAdd keyBits).natAdd (OracleRoutingCircuit.inputs L k w)

def encode {L k w keyBits known contextWidth : Nat}
    (c0 c1 : Bits L) (menu : Bits k) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) :
    Bits (inputs L k w keyBits known contextWidth) :=
  Fin.append (OracleRoutingCircuit.encode c0 c1 menu challenge (fun _ _ => false) false false)
    (Fin.append keys (Fin.append known0 (Fin.append known1 context)))

/-- The original encryption subgraph has a leading true seed and a separate
trailing guard. Physical NAND logic computes only the guard and message choice. -/
def prepare (L k w keyBits known contextWidth : Nat) (i : Fin L) :
    NandArithmetic.Circuit (inputs L k w keyBits known contextWidth) ((1+(keyBits+known))+1) :=
  (((KESelectorCircuit.constants (rawSlot L k w keyBits known contextWidth
        (OracleRoutingCircuit.outcomeSlot L k w 0))).mapOutput (fun _ : Fin 1 => 1)).fanout
    ((NandArithmetic.Circuit.select (keySlot L k w keyBits known contextWidth)).fanout
      (NandArithmetic.Circuit.muxWords
        ((@OracleRoutingCircuit.chosenMessage L k w i).relabel (rawSlot L k w keyBits known contextWidth))
        (NandArithmetic.Circuit.select (knownRightSlot L k w keyBits known contextWidth))
        (NandArithmetic.Circuit.select (knownLeftSlot L k w keyBits known contextWidth))))).fanout
    ((@OracleRoutingCircuit.fillerEnable L k w i).relabel (rawSlot L k w keyBits known contextWidth))

@[simp] theorem encode_raw {L k w keyBits known contextWidth : Nat}
    (c0 c1 : Bits L) (menu : Bits k) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) :
    encode c0 c1 menu challenge keys known0 known1 context ∘
      rawSlot L k w keyBits known contextWidth = OracleRoutingCircuit.encode c0 c1 menu challenge (fun _ _ => false) false false := by
  funext i; simp [encode,rawSlot]

@[simp] theorem encode_keys {L k w keyBits known contextWidth : Nat}
    (c0 c1 : Bits L) (menu : Bits k) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) :
    encode c0 c1 menu challenge keys known0 known1 context ∘
      keySlot L k w keyBits known contextWidth = keys := by
  funext i; simp [encode,keySlot]

@[simp] theorem encode_knownLeft {L k w keyBits known contextWidth : Nat}
    (c0 c1 : Bits L) (menu : Bits k) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) :
    encode c0 c1 menu challenge keys known0 known1 context ∘
      knownLeftSlot L k w keyBits known contextWidth = known0 := by
  funext i; simp [encode,knownLeftSlot]

@[simp] theorem encode_knownRight {L k w keyBits known contextWidth : Nat}
    (c0 c1 : Bits L) (menu : Bits k) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) :
    encode c0 c1 menu challenge keys known0 known1 context ∘
      knownRightSlot L k w keyBits known contextWidth = known1 := by
  funext i; simp [encode,knownRightSlot]

@[simp] theorem encode_context {L k w keyBits known contextWidth : Nat}
    (c0 c1 : Bits L) (menu : Bits k) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) :
    encode c0 c1 menu challenge keys known0 known1 context ∘
      contextSlot L k w keyBits known contextWidth = context := by
  funext i; simp [encode,contextSlot]

end NuSeal.EncodedCommonOracle

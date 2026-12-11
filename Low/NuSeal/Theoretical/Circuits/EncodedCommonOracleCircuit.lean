import Theoretical.Transfer.Encoded.EncodedCommonOracleCore
import Theoretical.Circuits.EncodedOracleDAGBundle

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! A new first-order conditional common-oracle controller. The encryption
argument is an actual lower circuit; the closed instantiation uses the concrete
KE fresh-tape/GC/gcIO/sender circuit, never an encryption operation symbol. -/
namespace NuSeal.EncodedCommonOracle
open EncodedOracleDAG FiniteRealLaw
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {σ : Signature} {L k w keyBits known contextWidth tapeWidth : Nat}

def filler (enc : Circuit σ ((1+(keyBits+known))+1) w) (i : Fin L) :
    Circuit (signature σ L k w contextWidth tapeWidth) (inputs L k w keyBits known contextWidth) w :=
  (Circuit.ofNand (prepare L k w keyBits known contextWidth i)).comp
    (enc.inl (backendSignature L k w contextWidth tapeWidth))

def fillers (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    Circuit (signature σ L k w contextWidth tapeWidth) (inputs L k w keyBits known contextWidth) (L*w) :=
  Circuit.bundleCount (filler enc)

/-- Retain all runtime values and replace only the freshly sampled fillers. -/
def routedInput (L k w keyBits known contextWidth : Nat) :
    Fin (OracleRoutingCircuit.inputs L k w) → Fin (inputs L k w keyBits known contextWidth+L*w) :=
  Fin.append (fun i : Fin L => (rawSlot L k w keyBits known contextWidth
    (@OracleRoutingCircuit.leftSlot L k w i)).castAdd (L*w))
  (Fin.append (fun i : Fin L => (rawSlot L k w keyBits known contextWidth
    (@OracleRoutingCircuit.rightSlot L k w i)).castAdd (L*w))
  (Fin.append (fun i : Fin k => (rawSlot L k w keyBits known contextWidth
    (@OracleRoutingCircuit.menuSlot L k w i)).castAdd (L*w))
  (Fin.append (fun i : Fin w => (rawSlot L k w keyBits known contextWidth
    (@OracleRoutingCircuit.challengeSlot L k w i)).castAdd (L*w))
  (Fin.append (fun i : Fin (L*w) => i.natAdd (inputs L k w keyBits known contextWidth))
    (fun i : Fin 2 => (rawSlot L k w keyBits known contextWidth
      (OracleRoutingCircuit.outcomeSlot L k w i)).castAdd (L*w))))))

/-- The decoder and independent fair bit each have one output wire. -/
def orientedInput (L k w keyBits known contextWidth : Nat) :
    Fin (OracleRoutingCircuit.inputs L k w) → Fin ((inputs L k w keyBits known contextWidth+L*w)+2) :=
  Fin.append (fun i : Fin L => (routedInput L k w keyBits known contextWidth
    (@OracleRoutingCircuit.leftSlot L k w i)).castAdd 2)
  (Fin.append (fun i : Fin L => (routedInput L k w keyBits known contextWidth
    (@OracleRoutingCircuit.rightSlot L k w i)).castAdd 2)
  (Fin.append (fun i : Fin k => (routedInput L k w keyBits known contextWidth
    (@OracleRoutingCircuit.menuSlot L k w i)).castAdd 2)
  (Fin.append (fun i : Fin w => (routedInput L k w keyBits known contextWidth
    (@OracleRoutingCircuit.challengeSlot L k w i)).castAdd 2)
  (Fin.append (fun i : Fin (L*w) => (routedInput L k w keyBits known contextWidth
    (@OracleRoutingCircuit.fillerFlatSlot L k w i)).castAdd 2)
    (fun i : Fin 2 => i.natAdd (inputs L k w keyBits known contextWidth+L*w))))))

def ciphertexts : Circuit (signature σ L k w contextWidth tapeWidth)
    (inputs L k w keyBits known contextWidth+L*w) (L*w) :=
  Circuit.ofNand ((OracleRoutingCircuit.ciphertextVector L k w).relabel
    (routedInput L k w keyBits known contextWidth))

def freshDecode : Circuit (signature σ L k w contextWidth tapeWidth)
    (inputs L k w keyBits known contextWidth+L*w) 1 :=
  ((Circuit.select (fun i : Fin contextWidth =>
    (contextSlot L k w keyBits known contextWidth i).castAdd (L*w))).fanout ciphertexts).comp
    (Circuit.oracle (σ := signature σ L k w contextWidth tapeWidth) (Sum.inr Backend.freshPrepEval))

def decodeAndFair : Circuit (signature σ L k w contextWidth tapeWidth)
    (inputs L k w keyBits known contextWidth+L*w) 2 :=
  freshDecode.fanout (callAlways (σ := signature σ L k w contextWidth tapeWidth)
    (Sum.inr Backend.fairBit) Fin.elim0)

def conditionalController (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    Circuit (signature σ L k w contextWidth tapeWidth) (inputs L k w keyBits known contextWidth) 1 :=
  ((fillers enc).keepInput.comp decodeAndFair.keepInput).comp
    (Circuit.ofNand ((OracleRoutingCircuit.orientedOutput L k w).relabel
      (orientedInput L k w keyBits known contextWidth)))

/-- One physical copy of each encryption subgraph, one fresh reset/decode, and
one fair output bit. This is a slot budget, not an opaque encryption charge. -/
theorem conditionalController_oracleCost (enc : Circuit σ ((1+(keyBits+known))+1) w)
    (price : (signature σ L k w contextWidth tapeWidth).Op → Nat) :
    (conditionalController enc).program.oracleCost price =
      L*enc.program.oracleCost (price ∘ Sum.inl)+
      price (Sum.inr Backend.freshPrepEval)+price (Sum.inr Backend.fairBit) := by
  simp [conditionalController,fillers,filler,decodeAndFair,freshDecode,ciphertexts,
    Circuit.ofNand,Circuit.select,Circuit.keepInput,Program.oracleCost,Function.comp_def,Nat.add_assoc]

end NuSeal.EncodedCommonOracle

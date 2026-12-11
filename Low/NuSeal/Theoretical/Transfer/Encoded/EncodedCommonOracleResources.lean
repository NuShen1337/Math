import Theoretical.Transfer.Encoded.EncodedCommonOracleLaw
import Theoretical.Primitives.EncodedKEEncryptionResources

/-! Resource bounds are derived from the constructed nodes, independently of
all public keys, raw menu words, payload noise, and primitive outputs. -/
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.EncodedCommonOracle
open EncodedOracleDAG
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {σ : Signature} {L k w keyBits known contextWidth tapeWidth : Nat}

@[simp] theorem nand_gates {n out : Nat} (c : NandArithmetic.Circuit n out) :
    (Circuit.ofNand (σ := σ) c).program.gates = c.gates := Program.gates_ofNand c.program
@[simp] theorem nand_constants {n out : Nat} (c : NandArithmetic.Circuit n out) :
    (Circuit.ofNand (σ := σ) c).program.constants = 0 := Program.constants_ofNand c.program
@[simp] theorem nand_calls {n out : Nat} (c : NandArithmetic.Circuit n out) :
    (Circuit.ofNand (σ := σ) c).program.calls = 0 := Program.calls_ofNand c.program

theorem prepare_gates (i : Fin L) :
    (prepare L k w keyBits known contextWidth i).gates =
      3+(@OracleRoutingCircuit.chosenMessage L k w i).gates+8*known+
      (@OracleRoutingCircuit.fillerEnable L k w i).gates := by simp [prepare]; omega

theorem prepare_gates_le (i : Fin L) :
    (prepare L k w keyBits known contextWidth i).gates ≤ 60*k+24+8*known := by
  rw [prepare_gates]
  have he := OracleRoutingCircuit.fillerEnable_gates_le (L := L) (k := k) (w := w) i
  have hm := OracleRoutingCircuit.chosenMessage_gates_le (L := L) (k := k) (w := w) i
  omega

theorem conditionalController_constants (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    (conditionalController (L := L) (k := k) (contextWidth := contextWidth) (tapeWidth := tapeWidth) enc).program.constants =
      L*enc.program.constants+2 := by
  simp [conditionalController,fillers,filler,decodeAndFair,freshDecode,ciphertexts,callAlways,
    Circuit.keepInput,Circuit.select,Program.constants]

theorem conditionalController_calls (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    (conditionalController (L := L) (k := k) (contextWidth := contextWidth) (tapeWidth := tapeWidth) enc).program.calls =
      L*enc.program.calls+2 := by
  simp [conditionalController,fillers,filler,decodeAndFair,freshDecode,ciphertexts,callAlways,
    Circuit.keepInput,Circuit.select,Program.calls]

theorem conditionalController_gates (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    (conditionalController (L := L) (k := k) (contextWidth := contextWidth) (tapeWidth := tapeWidth) enc).program.gates =
      (∑ i : Fin L, (prepare L k w keyBits known contextWidth i).gates)+L*enc.program.gates+
      (OracleRoutingCircuit.ciphertextVector L k w).gates+(OracleRoutingCircuit.orientedOutput L k w).gates := by
  simp [conditionalController,fillers,filler,decodeAndFair,freshDecode,ciphertexts,callAlways,
    Circuit.keepInput,Circuit.select,Program.gates,Finset.sum_add_distrib,Nat.add_assoc]

def nandBudget (L k w known encGates : Nat) :=
  L*(60*k+24+8*known+encGates)+L*w*(40*k+15)+2*L*(40*k+12)+22

theorem conditionalController_gates_le (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    (conditionalController (L := L) (k := k) (contextWidth := contextWidth) (tapeWidth := tapeWidth) enc).program.gates ≤
      nandBudget L k w known enc.program.gates := by
  rw [conditionalController_gates]
  have hp : (∑ i : Fin L, (prepare L k w keyBits known contextWidth i).gates) ≤ L*(60*k+24+8*known) := by
    calc
      _ ≤ ∑ _i : Fin L, (60*k+24+8*known) := Finset.sum_le_sum (fun i _ => prepare_gates_le i)
      _ = _ := by simp
  have hc := OracleRoutingCircuit.ciphertextVector_gates_le L k w
  have ho := OracleRoutingCircuit.orientedOutput_gates_le L k w
  unfold nandBudget
  nlinarith

attribute [local irreducible] conditionalController
/-- Literal wire allocation, charging every classical gate and returned oracle bit. -/
theorem conditionalController_wires (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    (conditionalController (L := L) (k := k) (contextWidth := contextWidth) (tapeWidth := tapeWidth) enc).wires =
      inputs L k w keyBits known contextWidth+
      (L*enc.program.constants+2)+
      ((∑ i : Fin L, (prepare L k w keyBits known contextWidth i).gates)+L*enc.program.gates+
        (OracleRoutingCircuit.ciphertextVector L k w).gates+(OracleRoutingCircuit.orientedOutput L k w).gates)+
      (L*enc.program.oracleCost σ.outputArity+2) := by
  have h := (conditionalController (L := L) (k := k) (contextWidth := contextWidth)
    (tapeWidth := tapeWidth) enc).program.wire_count
  rw [conditionalController_constants,conditionalController_gates,
    EncodedKEEncryption.oracleWires_eq_cost,conditionalController_oracleCost] at h
  simpa [signature,sumSignature,backendSignature,Function.comp_def] using h

end NuSeal.EncodedCommonOracle

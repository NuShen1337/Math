import Theoretical.Primitives.EncodedKEEncryption
-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000
namespace NuSeal.EncodedKEEncryption
open NandArithmetic GarblingCircuit
variable {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}

theorem encryptionCircuitBase_oracleCost (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) (price : Primitive → Nat) :
    (encryptionCircuitBase (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).program.oracleCost price =
      price .fairBits+price .gcIO+calls Lw r*price .sender := by
  simp [encryptionCircuitBase, conditionalCircuit, onlineCircuit, gcStage, senderStage,
    sampleCircuit, EncodedOracleDAG.Circuit.mapOutput, EncodedOracleDAG.Circuit.ofNand]
  omega
theorem encryptionCircuitBase_constants (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    (encryptionCircuitBase (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).program.constants = 0 := by
  simp [encryptionCircuitBase, conditionalCircuit, onlineCircuit, gcStage, senderStage,
    sampleCircuit, EncodedOracleDAG.Circuit.mapOutput, EncodedOracleDAG.Circuit.ofNand]
theorem encryptionCircuitBase_gates (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    (encryptionCircuitBase (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).program.gates =
      (prepareCircuit (keyWidth := keyWidth) f c).gates := by
  simp [encryptionCircuitBase, conditionalCircuit, onlineCircuit, gcStage, senderStage,
    sampleCircuit, EncodedOracleDAG.Circuit.mapOutput, EncodedOracleDAG.Circuit.ofNand, NandArithmetic.Circuit.gates]
theorem encryptionCircuitBase_calls (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    (encryptionCircuitBase (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).program.calls =
      2+calls Lw r := by
  simp [encryptionCircuitBase, conditionalCircuit, onlineCircuit, gcStage, senderStage,
    sampleCircuit, EncodedOracleDAG.Circuit.mapOutput, EncodedOracleDAG.Circuit.ofNand]
  omega
/-- Exactly one uniform-tape slot, one gcIO slot, and one sender per label bit. -/
theorem encryptionCircuit_oracleCost (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg)
    (price : Primitive → Nat) :
    (encryptionCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).program.oracleCost price =
      price .fairBits+price .gcIO+calls Lw r*price .sender := by
  rw [encryptionCircuit, EncodedOracleDAG.Circuit.guard_oracleCost, encryptionCircuitBase_oracleCost]
theorem encryptionCircuit_calls (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    (encryptionCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).program.calls =
      2+calls Lw r := by rw [encryptionCircuit, EncodedOracleDAG.Circuit.guard_calls, encryptionCircuitBase_calls]
theorem encryptionCircuit_constants (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    (encryptionCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).program.constants = 0 := by
  rw [encryptionCircuit, EncodedOracleDAG.Circuit.guard_constants, encryptionCircuitBase_constants]
theorem encryptionCircuit_gates (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    (encryptionCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).program.gates =
      (prepareCircuit (keyWidth := keyWidth) f c).gates+2*(2+calls Lw r) := by
  rw [encryptionCircuit, EncodedOracleDAG.Circuit.guard_gates, encryptionCircuitBase_gates, encryptionCircuitBase_calls]
def nandBound (Lw known r k fg cg keyWidth : Nat) :=
  15+((Lw+known)*(2*k))*(3+fg)+GCProgramSerialization.serializationBound (Lw+known) r k fg cg+
    (known*(1+r))*(4+r*8)+((Lw*KE.labelBits r)*(keyWidth+2))*14+2*(2+calls Lw r)
theorem encryptionCircuit_gates_le (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    (encryptionCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).program.gates ≤
      nandBound Lw known r k fg cg keyWidth := by
  rw [encryptionCircuit_gates]
  exact Nat.add_le_add_right (prepareCircuit_gates_le f c) _
/-- A uniform tape is charged by its fair-bit width, not as one fair bit. -/
def fairCoinPrice (Lw known r : Nat) : Primitive → Nat
  | .fairBits => freshLength (Lw+known) r | .gcIO => 0 | .sender => 0
theorem encryptionCircuit_fairCoinBits (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    (encryptionCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).program.oracleCost
      (fairCoinPrice Lw known r) = freshLength (Lw+known) r := by
  rw [encryptionCircuit_oracleCost]; simp [fairCoinPrice]
theorem encryptionCircuit_primitiveBitVolume (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    (encryptionCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).program.oracleCost
      (fun op => (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth).inputArity op+
        (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth).outputArity op) =
      freshLength (Lw+known) r+(gcWidth Lw known r k fg cg+codeWidth)+calls Lw r*(keyWidth+2+responseWidth) := by
  rw [encryptionCircuit_oracleCost]; simp [encryptionSignature, signature]
theorem oracleWires_eq_cost {σ : EncodedOracleDAG.Signature} {n w : Nat} (p : EncodedOracleDAG.Program σ n w) :
    p.oracleWires = p.oracleCost σ.outputArity := by
  induction p <;> simp_all [EncodedOracleDAG.Program.oracleWires, EncodedOracleDAG.Program.oracleCost]
attribute [local irreducible] encryptionCircuit encryptionCircuitBase prepareCircuit conditionalCircuit onlineCircuit sampleCircuit

theorem encryptionCircuit_wires (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    (encryptionCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).wires =
      (publicLength Lw known keyWidth+1)+
        ((prepareCircuit (keyWidth := keyWidth) f c).gates+2*(2+calls Lw r))+
        (freshLength (Lw+known) r+codeWidth+calls Lw r*responseWidth) := by
  have h := (encryptionCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth) f c).program.wire_count
  rw [encryptionCircuit_constants, encryptionCircuit_gates, oracleWires_eq_cost, encryptionCircuit_oracleCost] at h
  simpa [encryptionSignature, signature] using h
theorem encryptionCircuit_execute_cost_le (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg)
    (sem : EncodedOracleDAG.Semantics (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth))
    (price : Primitive → Nat) (x : Bits (publicLength Lw known keyWidth+1))
    (s : ((encryptionCircuit f c).execute sem x).Space) :
    KernelExecutionCore.traceCost (fun e : EncodedOracleDAG.Event
      (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth) => price e.1)
      (((encryptionCircuit f c).execute sem x).events s) ≤ price .fairBits+price .gcIO+calls Lw r*price .sender := by
  have h := (encryptionCircuit f c).program.execute_traceCost_le sem price x s
  rw [encryptionCircuit_oracleCost] at h
  exact h
end NuSeal.EncodedKEEncryption

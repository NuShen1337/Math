import Theoretical.Primitives.EncodedKEHybridEndpoints

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Exact physical resource counts for the complete sender and IO tests.
All bounds are uniform in keys, selectors, contexts, labels and challenges. -/
namespace NuSeal.EncodedKEHybrid
open EncodedOracleDAG EncodedKEEncryption

section IO
variable {Lw known r keyWidth codeWidth responseWidth : Nat}
  (τ : Signature) (freshWidth descriptorWidth : Nat)
  (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
  (labels : Garbling.Labels (Lw+known) (Bits r))
  (final : Circuit (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ)
    (ciphertextLength Lw known r codeWidth responseWidth) 1)

@[simp] theorem ioCipherCircuit_constants :
    (ioCipherCircuit (codeWidth := codeWidth) (responseWidth := responseWidth) freshWidth descriptorWidth keys selector labels).program.constants =
      (Lw+known)*(1+r)+postAdviceWidth Lw keyWidth := by
  simp [ioCipherCircuit,Circuit.select,Program.constants]
@[simp] theorem ioCipherCircuit_gates :
    (ioCipherCircuit (codeWidth := codeWidth) (responseWidth := responseWidth) freshWidth descriptorWidth keys selector labels).program.gates = 0 := by
  simp [ioCipherCircuit,Circuit.select,Program.gates]
@[simp] theorem ioCipherCircuit_calls :
    (ioCipherCircuit (codeWidth := codeWidth) (responseWidth := responseWidth) freshWidth descriptorWidth keys selector labels).program.calls =
      Lw*KE.labelBits r := by
  simp [ioCipherCircuit,Circuit.select,Program.calls]
@[simp] theorem ioCipherCircuit_oracleCost (price : Primitive → Nat) :
    (ioCipherCircuit (codeWidth := codeWidth) (responseWidth := responseWidth) freshWidth descriptorWidth keys selector labels).program.oracleCost price =
      (Lw*KE.labelBits r)*price .sender := by
  simp [ioCipherCircuit,Circuit.select,Program.oracleCost]

@[simp] theorem ioTestCircuit_constants :
    (ioTestCircuit τ freshWidth descriptorWidth keys selector labels final).program.constants =
      (Lw+known)*(1+r)+postAdviceWidth Lw keyWidth+final.program.constants := by
  simp [ioTestCircuit]
@[simp] theorem ioTestCircuit_gates :
    (ioTestCircuit τ freshWidth descriptorWidth keys selector labels final).program.gates = final.program.gates := by
  simp [ioTestCircuit]
@[simp] theorem ioTestCircuit_calls :
    (ioTestCircuit τ freshWidth descriptorWidth keys selector labels final).program.calls =
      Lw*KE.labelBits r+final.program.calls := by simp [ioTestCircuit]
@[simp] theorem ioTestCircuit_oracleCost
    (price : (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ).Op → Nat) :
    (ioTestCircuit τ freshWidth descriptorWidth keys selector labels final).program.oracleCost price =
      (Lw*KE.labelBits r)*price (Sum.inl .sender)+final.program.oracleCost price := by
  simp [ioTestCircuit,Function.comp_def]
end IO

theorem oracleWires_eq_outputCost {σ : Signature} {n w : Nat} (p : Program σ n w) :
    p.oracleWires = p.oracleCost σ.outputArity := by
  induction p <;> simp_all [Program.oracleWires,Program.oracleCost]

section IOwires
variable {Lw known r keyWidth codeWidth responseWidth : Nat}
  (τ : Signature) (freshWidth descriptorWidth : Nat)
  (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
  (labels : Garbling.Labels (Lw+known) (Bits r))
  (final : Circuit (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ)
    (ciphertextLength Lw known r codeWidth responseWidth) 1)

theorem ioTestCircuit_wires :
    (ioTestCircuit τ freshWidth descriptorWidth keys selector labels final).wires =
      codeWidth+((Lw+known)*(1+r)+postAdviceWidth Lw keyWidth+final.program.constants)+
        final.program.gates+((Lw*KE.labelBits r)*responseWidth+final.program.oracleWires) := by
  have hw := (ioTestCircuit τ freshWidth descriptorWidth keys selector labels final).program.wire_count
  rw [ioTestCircuit_constants,ioTestCircuit_gates,oracleWires_eq_outputCost,ioTestCircuit_oracleCost] at hw
  rw [← oracleWires_eq_outputCost final.program] at hw
  simpa only [sumSignature,signature,Sum.elim_inl] using hw
end IOwires

section Sender
variable {Lw known r keyWidth codeWidth responseWidth : Nat}
  (τ : Signature) (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth)
  (pub : KE.Public known r (Bits codeWidth)) (payload : KE.Calls Lw r → Bool → Bool) (j : KE.Calls Lw r)
  (final : Circuit (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ)
    (ciphertextLength Lw known r codeWidth responseWidth) 1)

@[simp] theorem senderTestCircuit_constants :
    (senderTestCircuit τ freshWidth descriptorWidth keys pub payload j final).program.constants =
      senderAdviceWidth Lw known r keyWidth codeWidth+final.program.constants := by simp [senderTestCircuit]
@[simp] theorem senderTestCircuit_gates :
    (senderTestCircuit τ freshWidth descriptorWidth keys pub payload j final).program.gates = final.program.gates := by
  simp [senderTestCircuit]
@[simp] theorem senderTestCircuit_calls :
    (senderTestCircuit τ freshWidth descriptorWidth keys pub payload j final).program.calls =
      Lw*KE.labelBits r+final.program.calls := by simp [senderTestCircuit]
@[simp] theorem senderTestCircuit_oracleCost
    (price : (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ).Op → Nat) :
    (senderTestCircuit τ freshWidth descriptorWidth keys pub payload j final).program.oracleCost price =
      (Lw*KE.labelBits r)*price (Sum.inl .sender)+final.program.oracleCost price := by
  simp [senderTestCircuit,Function.comp_def]
theorem senderTestCircuit_wires :
    (senderTestCircuit τ freshWidth descriptorWidth keys pub payload j final).wires =
      responseWidth+(senderAdviceWidth Lw known r keyWidth codeWidth+final.program.constants)+
        final.program.gates+((Lw*KE.labelBits r)*responseWidth+final.program.oracleWires) := by
  have hw := (senderTestCircuit τ freshWidth descriptorWidth keys pub payload j final).program.wire_count
  rw [senderTestCircuit_constants,senderTestCircuit_gates,oracleWires_eq_outputCost,senderTestCircuit_oracleCost] at hw
  rw [← oracleWires_eq_outputCost final.program] at hw
  simpa only [sumSignature,signature,Sum.elim_inl] using hw
end Sender

section Endpoint
variable {Lw known r keyWidth codeWidth responseWidth : Nat}
  (τ : Signature) (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth)
  (selector : Bits Lw) (x : Bits known)
  (context : Garbling.Output (Lw+known) (Bits r) (Bits codeWidth)) (j : KE.Calls Lw r)
  (final : Circuit (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ)
    (ciphertextLength Lw known r codeWidth responseWidth) 1)

@[simp] theorem senderEndpointCircuit_constants :
    (senderEndpointCircuit τ freshWidth descriptorWidth keys selector x context j final).program.constants =
      senderAdviceWidth Lw known r keyWidth codeWidth+final.program.constants := by simp [senderEndpointCircuit]
@[simp] theorem senderEndpointCircuit_gates :
    (senderEndpointCircuit τ freshWidth descriptorWidth keys selector x context j final).program.gates = final.program.gates := by
  simp [senderEndpointCircuit]
@[simp] theorem senderEndpointCircuit_calls :
    (senderEndpointCircuit τ freshWidth descriptorWidth keys selector x context j final).program.calls =
      Lw*KE.labelBits r+final.program.calls := by simp [senderEndpointCircuit]
@[simp] theorem senderEndpointCircuit_oracleCost
    (price : (sumSignature (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) τ).Op → Nat) :
    (senderEndpointCircuit τ freshWidth descriptorWidth keys selector x context j final).program.oracleCost price =
      (Lw*KE.labelBits r)*price (Sum.inl .sender)+final.program.oracleCost price := by simp [senderEndpointCircuit]
theorem senderEndpointCircuit_wires :
    (senderEndpointCircuit τ freshWidth descriptorWidth keys selector x context j final).wires =
      responseWidth+(senderAdviceWidth Lw known r keyWidth codeWidth+final.program.constants)+
        final.program.gates+((Lw*KE.labelBits r)*responseWidth+final.program.oracleWires) := by
  exact senderTestCircuit_wires τ freshWidth descriptorWidth keys _ _ j final
end Endpoint

end NuSeal.EncodedKEHybrid

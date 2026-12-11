import Theoretical.Primitives.EncodedKEHybridReceiverFactory
import Theoretical.Primitives.EncodedKEHybridGC

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! The complete image-receiver endpoint: fresh fair bits, physical first
messages, exact serialized GC program, online gcIO, every selected outer
sender, then the supplied common-oracle DAG. -/
namespace NuSeal.EncodedKEHybridReceiver
open NandArithmetic GarblingCircuit FiniteRealLaw

/-- The final common-oracle circuit is physically appended, including every
backend call, rather than represented by an opaque host test. -/
def receiverCircuit {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (τ : EncodedOracleDAG.Signature) (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) (keys : Fin Lw → Bits keyWidth)
    (selector : Bits Lw) (input : Bits known) (j : Fin (Lw+known))
    (finalCircuit : EncodedOracleDAG.Circuit
      (EncodedOracleDAG.sumSignature (signature (Lw+known) r k fg cg keyWidth codeWidth responseWidth) τ)
      (EncodedKEEncryption.ciphertextLength Lw known r codeWidth responseWidth) 1) :
    EncodedOracleDAG.Circuit
      (EncodedOracleDAG.sumSignature (signature (Lw+known) r k fg cg keyWidth codeWidth responseWidth) τ) k 1 :=
  ((receiverFactory f c j (KE.joinInput selector input)
    (EncodedKEHybrid.gcPostprocessCircuit (freshLength (Lw+known) r)
      (descriptionLength (Lw+known) r k 2 fg cg) keys selector)).inl τ).comp finalCircuit

theorem receiverCircuit_exact {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (τ : EncodedOracleDAG.Signature) (backend : EncodedOracleDAG.Semantics τ)
    {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits (descriptionLength (Lw+known) r k 2 fg cg) → FiniteRealLaw (Bits codeWidth))
    (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg)
    (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) (input : Bits known) (j : Fin (Lw+known))
    (finalCircuit : EncodedOracleDAG.Circuit
      (EncodedOracleDAG.sumSignature (signature (Lw+known) r k fg cg keyWidth codeWidth responseWidth) τ)
      (EncodedKEEncryption.ciphertextLength Lw known r codeWidth responseWidth) 1)
    (test : Test (KE.Ciphertext Lw known r (Bits codeWidth) (Bits responseWidth)))
    (hfinal : ∀ ciphertext, (finalCircuit.eval (EncodedOracleDAG.sumSemantics
        (EncodedKEEncryption.primitiveSemantics outer gcIO) backend)
      (EncodedKEEncryption.encodeCiphertext ciphertext)).map (fun bits => bits 0) = test ciphertext)
    (challenge : Bits k) :
    ((receiverCircuit τ f c keys selector input j finalCircuit).eval
      (EncodedOracleDAG.sumSemantics (EncodedKEEncryption.primitiveSemantics outer gcIO) backend)
      challenge).map (fun bits => bits 0) =
      ProductHybrid.challengeTest (uniform (KE.ImageTape r)) (Garbling.hiddenEncoder (first f) j.val) j
        (Garbling.receiverTest (first f) (fun p => gcIO (description (optionCode f p))) c
          (KE.joinInput selector input) (KE.garblingTest outer keys selector test)) challenge := by
  rw [receiverCircuit, EncodedOracleDAG.Circuit.eval_comp, EncodedOracleDAG.Circuit.eval_inl,
    EncodedOracleDAG.leftSemantics_sum, receiverFactory_eval]
  rw [← raw_receiverTest f c j (KE.joinInput selector input) gcIO
    (KE.garblingTest outer keys selector test) challenge]
  apply eq_of_expect_eq
  intro observe
  simp only [expect_map,expect_bind]
  apply expect_congr
  intro raw
  rw [prepareCircuit_exact]
  simp only [readInput_packInput,readChallenge_packInput,readMask_packInput,readTape_packInput]
  rw [EncodedKEHybrid.gcPostprocessCircuit_exact]
  simp only [expect_map,expect_bind,KE.garblingTest]
  apply expect_congr
  intro code
  apply expect_congr
  intro ciphertext
  simpa only [expect_map] using congrArg (fun law => law.expect observe) (hfinal ciphertext)

@[simp] theorem receiverCircuit_constants {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (τ : EncodedOracleDAG.Signature) (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) (keys : Fin Lw → Bits keyWidth)
    (selector : Bits Lw) (input : Bits known) (j : Fin (Lw+known))
    (finalCircuit : EncodedOracleDAG.Circuit
      (EncodedOracleDAG.sumSignature (signature (Lw+known) r k fg cg keyWidth codeWidth responseWidth) τ)
      (EncodedKEEncryption.ciphertextLength Lw known r codeWidth responseWidth) 1) :
    (receiverCircuit τ f c keys selector input j finalCircuit).program.constants =
      (Lw+known)+3+EncodedKEHybrid.postAdviceWidth Lw keyWidth+finalCircuit.program.constants := by
  simp [receiverCircuit, EncodedOracleDAG.Circuit.inl]
  omega

theorem receiverCircuit_gates_le {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (τ : EncodedOracleDAG.Signature) (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) (keys : Fin Lw → Bits keyWidth)
    (selector : Bits Lw) (input : Bits known) (j : Fin (Lw+known))
    (finalCircuit : EncodedOracleDAG.Circuit
      (EncodedOracleDAG.sumSignature (signature (Lw+known) r k fg cg keyWidth codeWidth responseWidth) τ)
      (EncodedKEEncryption.ciphertextLength Lw known r codeWidth responseWidth) 1) :
    (receiverCircuit τ f c keys selector input j finalCircuit).program.gates ≤
      preparationBound (Lw+known) r k fg cg+finalCircuit.program.gates := by
  simp only [receiverCircuit, EncodedOracleDAG.Circuit.gates_comp,
    EncodedOracleDAG.Circuit.inl,EncodedOracleDAG.Program.gates_inl]
  have h := receiverFactory_gates_le f c j (KE.joinInput selector input)
    (EncodedKEHybrid.gcPostprocessCircuit (known := known) (r := r) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (freshLength (Lw+known) r)
      (descriptionLength (Lw+known) r k 2 fg cg) keys selector)
  simp only [EncodedKEHybrid.gcPostprocessCircuit_gates,Nat.add_zero] at h
  exact Nat.add_le_add_right h _

@[simp] theorem receiverCircuit_calls {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (τ : EncodedOracleDAG.Signature) (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) (keys : Fin Lw → Bits keyWidth)
    (selector : Bits Lw) (input : Bits known) (j : Fin (Lw+known))
    (finalCircuit : EncodedOracleDAG.Circuit
      (EncodedOracleDAG.sumSignature (signature (Lw+known) r k fg cg keyWidth codeWidth responseWidth) τ)
      (EncodedKEEncryption.ciphertextLength Lw known r codeWidth responseWidth) 1) :
    (receiverCircuit τ f c keys selector input j finalCircuit).program.calls =
      2+Lw*KE.labelBits r+finalCircuit.program.calls := by
  simp [receiverCircuit, EncodedOracleDAG.Circuit.inl]
  omega

@[simp] theorem receiverCircuit_oracleCost {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (τ : EncodedOracleDAG.Signature) (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) (keys : Fin Lw → Bits keyWidth)
    (selector : Bits Lw) (input : Bits known) (j : Fin (Lw+known))
    (finalCircuit : EncodedOracleDAG.Circuit
      (EncodedOracleDAG.sumSignature (signature (Lw+known) r k fg cg keyWidth codeWidth responseWidth) τ)
      (EncodedKEEncryption.ciphertextLength Lw known r codeWidth responseWidth) 1)
    (price : (EncodedOracleDAG.sumSignature
      (signature (Lw+known) r k fg cg keyWidth codeWidth responseWidth) τ).Op → Nat) :
    (receiverCircuit τ f c keys selector input j finalCircuit).program.oracleCost price =
      price (Sum.inl .fairBits)+price (Sum.inl .gcIO)+(Lw*KE.labelBits r)*price (Sum.inl .sender)+
        finalCircuit.program.oracleCost price := by
  simp [receiverCircuit, Function.comp_def]
  omega

theorem oracleWires_eq_outputCost {σ : EncodedOracleDAG.Signature} {n w : Nat}
    (p : EncodedOracleDAG.Program σ n w) : p.oracleWires = p.oracleCost σ.outputArity := by
  induction p <;> simp_all [EncodedOracleDAG.Program.oracleWires,EncodedOracleDAG.Program.oracleCost]

theorem receiverCircuit_wires_le {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (τ : EncodedOracleDAG.Signature) (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) (keys : Fin Lw → Bits keyWidth)
    (selector : Bits Lw) (input : Bits known) (j : Fin (Lw+known))
    (finalCircuit : EncodedOracleDAG.Circuit
      (EncodedOracleDAG.sumSignature (signature (Lw+known) r k fg cg keyWidth codeWidth responseWidth) τ)
      (EncodedKEEncryption.ciphertextLength Lw known r codeWidth responseWidth) 1) :
    (receiverCircuit τ f c keys selector input j finalCircuit).wires ≤
      k+((Lw+known)+3+EncodedKEHybrid.postAdviceWidth Lw keyWidth+finalCircuit.program.constants)+
        (preparationBound (Lw+known) r k fg cg+finalCircuit.program.gates)+
        (freshLength (Lw+known) r+codeWidth+(Lw*KE.labelBits r)*responseWidth+
          finalCircuit.program.oracleWires) := by
  have hw := (receiverCircuit τ f c keys selector input j finalCircuit).program.wire_count
  rw [receiverCircuit_constants,oracleWires_eq_outputCost,receiverCircuit_oracleCost] at hw
  have hg := receiverCircuit_gates_le τ f c keys selector input j finalCircuit
  rw [← oracleWires_eq_outputCost finalCircuit.program] at hw
  simp only [EncodedOracleDAG.sumSignature,signature,EncodedKEEncryption.signature,Sum.elim_inl] at hw
  omega
end NuSeal.EncodedKEHybridReceiver

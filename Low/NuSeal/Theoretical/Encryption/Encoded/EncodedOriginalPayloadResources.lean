import Theoretical.Encryption.Encoded.EncodedOriginalPayloadContext
import Theoretical.Circuits.InnerMatrixEncryptionTM2Resources

/-! # Measured resources of repeated original payload encryption
The circuit has exactly R copies of the original raw-encryption graph. The
complete fair tape, ordinary public-key input and output widths are charged.
These are nonuniform polynomial families; uniform circuit generation and any
cryptographic adversary-class admission are separate obligations.
-/
noncomputable section
namespace NuSeal.EncodedOriginalPayload
open InnerMatrixScheme InnerMatrixEncryptionCircuit NandArithmetic WrapperResources
open NandMachineFamilyResources

set_option maxHeartbeats 4000000

attribute [local irreducible] Config.bq Config.m Config.residueWidth Config.noiseWidth
  Config.payloadLength publicWidth tapeWidth inputWidth repeatedTapeWidth
  repeatedCircuit rawEncryptionCircuit

theorem publicWidth_le_rawLength (c : Config) : publicWidth c ≤ rawLength c := by
  rw [publicWidth_eq, rawLength_eq]
  omega

theorem tapeWidth_le_rawLength (c : Config) : tapeWidth c ≤ rawLength c := by
  rw [tapeWidth_eq, rawLength_eq]
  omega

/-- Linear replication overhead over the original actual sampler/encryptor bound. -/
theorem repeatedCircuit_gates_le (c : Config) (R : Nat) :
    (repeatedCircuit c R).gates ≤ R * rawGateBound c := by
  rw [repeatedCircuit_gates]
  exact Nat.mul_le_mul_left R (rawEncryptionCircuit_gates_le c)

/-- Both explicit public key and the complete fair-bit tape have polynomial width. -/
theorem encoding_polynomiallyBounded (c : Nat → Config)
    (hn : PolynomiallyBounded (fun N => (c N).n))
    (hb : PolynomiallyBounded (fun N => (c N).b))
    (hk : PolynomiallyBounded (fun N => (c N).k)) :
    PolynomiallyBounded (fun N => publicWidth (c N)) ∧
    PolynomiallyBounded (fun N => tapeWidth (c N)) := by
  have hi := (InnerMatrixEncryptionCircuit.size_bounds c hn hb hk).1
  exact ⟨polynomiallyBounded_of_le hi (fun N => publicWidth_le_rawLength (c N)),
    polynomiallyBounded_of_le hi (fun N => tapeWidth_le_rawLength (c N))⟩

/-- Width and gate envelopes derive from numerical dimensions and repetitions. -/
theorem circuit_polynomiallyBounded (c : Nat → Config) (R : Nat → Nat)
    (hn : PolynomiallyBounded (fun N => (c N).n))
    (hb : PolynomiallyBounded (fun N => (c N).b))
    (hk : PolynomiallyBounded (fun N => (c N).k))
    (hR : PolynomiallyBounded R) :
    PolynomiallyBounded (fun N => inputWidth (c N) (R N)) ∧
    PolynomiallyBounded (fun N => R N * (c N).payloadLength) ∧
    PolynomiallyBounded (fun N => (repeatedCircuit (c N) (R N)).gates) := by
  obtain ⟨hp, ht⟩ := encoding_polynomiallyBounded c hn hb hk
  have ho := (InnerMatrixEncryptionCircuit.size_bounds c hn hb hk).2.2
  refine ⟨?_, polynomiallyBounded_mul hR ho, ?_⟩
  · simp only [inputWidth, repeatedTapeWidth]
    exact polynomiallyBounded_add hp
      (polynomiallyBounded_add (polynomiallyBounded_const 1) (polynomiallyBounded_mul hR ht))
  · simp only [repeatedCircuit_gates]
    exact polynomiallyBounded_mul hR (rawEncryption_gates_polynomiallyBounded c hn hb hk)

/-- Complete serialized control and actual deterministic execution clock. -/
theorem machine_polynomiallyBounded (c : Nat → Config) (R : Nat → Nat)
    (hn : PolynomiallyBounded (fun N => (c N).n))
    (hb : PolynomiallyBounded (fun N => (c N).b))
    (hk : PolynomiallyBounded (fun N => (c N).k))
    (hR : PolynomiallyBounded R) :
    PolynomiallyBounded (fun N => NandTM2Framing.totalClock (repeatedCircuit (c N) (R N))) ∧
    PolynomiallyBounded (fun N =>
      (ConcreteFramedVerifierTM2.controlBits (repeatedCircuit (c N) (R N))).length) := by
  obtain ⟨hi, ho, hg⟩ := circuit_polynomiallyBounded c R hn hb hk hR
  exact ⟨totalClock_polynomiallyBounded _ hi hg ho,
    controlBits_polynomiallyBounded _ hi hg ho⟩

/-- The actual fixed machine emits the literal original repeated payload. -/
def machineOutputsInTime (c : Config) (hc : c.Fits) (R : Nat)
    (pk : PublicKey c) (b : Bool) (tape : Bits (repeatedTapeWidth c R)) :
    Turing.TM2OutputsInTime (NandTM2Framing.circuitMachine (repeatedCircuit c R))
      (List.ofFn (encodeInput c R pk b tape))
      (some (List.ofFn (repeatEncrypt c R pk b (decodeRepeatedTape c R tape))))
      (NandTM2Framing.totalClock (repeatedCircuit c R)) where
  steps := NandTM2Framing.totalClock (repeatedCircuit c R)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, repeatedCircuit_eval c hc] using
      (NandTM2Framing.outputsInExactTime (repeatedCircuit c R) (encodeInput c R pk b tape)).evals_in_steps
  steps_le_m := le_rfl

/-- Fixed polynomial clock/control envelopes cover all runtime keys and tapes. -/
theorem family_implementation (c : Nat → Config) (hc : ∀ N, (c N).Fits) (R : Nat → Nat)
    (hn : PolynomiallyBounded (fun N => (c N).n))
    (hb : PolynomiallyBounded (fun N => (c N).b))
    (hk : PolynomiallyBounded (fun N => (c N).k))
    (hR : PolynomiallyBounded R) :
    ∃ clock control : Monomial, ∀ N,
      (ConcreteFramedVerifierTM2.controlBits (repeatedCircuit (c N) (R N))).length ≤ control.eval N ∧
      ∀ (pk : PublicKey (c N)) (b : Bool) (tape : Bits (repeatedTapeWidth (c N) (R N))),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (repeatedCircuit (c N) (R N)))
          (List.ofFn (encodeInput (c N) (R N) pk b tape))
          (some (List.ofFn (repeatEncrypt (c N) (R N) pk b
            (decodeRepeatedTape (c N) (R N) tape)))) (clock.eval N)) := by
  obtain ⟨clock, ht⟩ := (machine_polynomiallyBounded c R hn hb hk hR).1
  obtain ⟨control, hcontrol⟩ := (machine_polynomiallyBounded c R hn hb hk hR).2
  refine ⟨clock, control, fun N => ⟨hcontrol N, fun pk b tape => ?_⟩⟩
  exact ⟨{
    steps := NandTM2Framing.totalClock (repeatedCircuit (c N) (R N))
    evals_in_steps := by
      simpa only [NandTM2Framing.outputsInExactTime, repeatedCircuit_eval _ (hc N)] using
        (NandTM2Framing.outputsInExactTime (repeatedCircuit (c N) (R N))
          (encodeInput (c N) (R N) pk b tape)).evals_in_steps
    steps_le_m := ht N
  }⟩

/-- A larger ordinary context changes no gates and is fully charged as input. -/
theorem context_polynomiallyBounded (c : Nat → Config) (R contextWidth : Nat → Nat)
    (publicSelector : ∀ N, Fin (publicWidth (c N)) → Fin (contextWidth N))
    (hn : PolynomiallyBounded (fun N => (c N).n))
    (hb : PolynomiallyBounded (fun N => (c N).b))
    (hk : PolynomiallyBounded (fun N => (c N).k))
    (hR : PolynomiallyBounded R) (hcontext : PolynomiallyBounded contextWidth) :
    PolynomiallyBounded (fun N => contextWidth N+(1+repeatedTapeWidth (c N) (R N))) ∧
    PolynomiallyBounded (fun N =>
      (contextCircuit (c N) (R N) (contextWidth N) (publicSelector N)).gates) := by
  have ht := (encoding_polynomiallyBounded c hn hb hk).2
  refine ⟨?_, ?_⟩
  · simp only [repeatedTapeWidth]
    exact polynomiallyBounded_add hcontext
      (polynomiallyBounded_add (polynomiallyBounded_const 1) (polynomiallyBounded_mul hR ht))
  · simp only [contextCircuit_gates]
    exact polynomiallyBounded_mul hR (rawEncryption_gates_polynomiallyBounded c hn hb hk)

/-- Original compiler dimensions discharge b and k automatically. -/
theorem compiler_circuit_polynomiallyBounded (p : Nat → Compiler.Parameters) (R : Nat → Nat)
    (hn : PolynomiallyBounded (fun N => (p N).n)) (hR : PolynomiallyBounded R) :
    PolynomiallyBounded (fun N => inputWidth (Config.ofCompiler (p N)) (R N)) ∧
    PolynomiallyBounded (fun N => R N * (Config.ofCompiler (p N)).payloadLength) ∧
    PolynomiallyBounded (fun N => (repeatedCircuit (Config.ofCompiler (p N)) (R N)).gates) :=
  circuit_polynomiallyBounded (fun N => Config.ofCompiler (p N)) R hn
    (polynomiallyBounded_of_le hn (fun N => parameter_b_le_n (p N)))
    (parameter_coefficients_polynomiallyBounded p hn) hR

end NuSeal.EncodedOriginalPayload

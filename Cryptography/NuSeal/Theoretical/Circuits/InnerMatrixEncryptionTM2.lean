import Theoretical.Probability.InnerMatrixEncryptionCircuitSamplers
import Theoretical.Compiler.CompilerTagCircuitResources

/-!
# Actual ordinary-bit TM2 for the original inner encryptTape

A single machine fixed by Config takes a dynamic public key, message, and every
bit of the original sampler tape. Its transition trace emits the original
canonical ciphertext payload. All arithmetic and finite-table sampling are
NAND syntax. Uniform parameter/table construction and global QPT admission
remain separate obligations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.InnerMatrixEncryptionCircuit
open NandArithmetic CompilerCompCircuit InnerMatrixScheme Turing Computability FiniteRealLaw
open scoped BigOperators

/-- Explicit per-word budget, covering public, mask and noise words. -/
def samplerFieldGateBound (c : Config) : Nat :=
  GaussianTableTM2.gateBudget c + 3 + c.tableEntries*(48*(c.bq+1)+2) +
    affineGateBound c.bq + 1 + c.residueWidth*(48*(c.bq+1)+2)

theorem rawFieldCircuit_gates_le (c : Config) (f : Field c) :
    (rawFieldCircuit c f).gates ≤ samplerFieldGateBound c := by
  rcases f with p | (r | e)
  · simp [rawFieldCircuit]
  · simp only [rawFieldCircuit, Circuit.gates_modWord, Circuit.gates_select]
    unfold samplerFieldGateBound
    omega
  · have h := shiftedResidue_gates_le (KESelectorCircuit.zero (rawLength c))
      (KESelectorCircuit.one (rawLength c)) c.bq c.q (c.n^2)
      ((GaussianTableTM2.circuit c).relabel (fun b => (rawNoiseWire c e b).castAdd 2))
    simp only [Circuit.gates_relabel, GaussianTableTM2.circuit_gates] at h
    change (shiftedResidue _ _ _ _ _ _).gates ≤ _
    unfold samplerFieldGateBound
    omega

def samplerGateBound (c : Config) : Nat := 3 + inputLength c * samplerFieldGateBound c

theorem samplerCircuit_gates_le (c : Config) : (samplerCircuit c).gates ≤ samplerGateBound c := by
  simp only [samplerCircuit, Circuit.gates_comp, Circuit.gates_fanout,
    Circuit.gates_select, KESelectorCircuit.constants_gates, Nat.zero_add,
    Circuit.gates_bundle, samplerGateBound]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _p : Fin (inputLength c), samplerFieldGateBound c := by
      apply Finset.sum_le_sum
      intro p _
      refine Fin.lastCases ?_ (fun j => ?_) p
      · simp
      · simp only [Fin.lastCases_castSucc, Circuit.gates_mapOutput]
        exact rawFieldCircuit_gates_le c _
    _ = _ := by simp

def rawGateBound (c : Config) : Nat := samplerGateBound c + gateBound c

theorem rawEncryptionCircuit_gates_le (c : Config) :
    (rawEncryptionCircuit c).gates ≤ rawGateBound c := by
  simpa only [rawEncryptionCircuit, Circuit.gates_comp, rawGateBound] using
    Nat.add_le_add (samplerCircuit_gates_le c) (encryptionCircuit_gates_le c)

def rawLiteralBound (c : Config) : Nat :=
  rawLength c + rawGateBound c*(2*(rawLength c+rawGateBound c)+3) +
    c.payloadLength*(rawLength c+rawGateBound c+2)+3

theorem rawEncryptionCircuit_literal_le (c : Config) :
    NandTM2Framing.literalSize (rawEncryptionCircuit c) ≤ rawLiteralBound c :=
  CompilerTagCircuit.literalSize_le_of_gates_le _ _ (rawEncryptionCircuit_gates_le c)

def rawTimeBound (c : Config) := 24*(rawLength c+rawLiteralBound c)^2

theorem rawEncryptionCircuit_clock_le (c : Config) :
    NandTM2Framing.totalClock (rawEncryptionCircuit c) ≤ rawTimeBound c := by
  have h := NandTM2Framing.totalClock_le (rawEncryptionCircuit c) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (rawEncryptionCircuit_literal_le c) _) 2))

theorem rawEncryptionCircuit_control_le (c : Config) :
    (NandTM2Framing.controlDescription (NandTM2Framing.header (rawLength c))
      (NandTM2Framing.suffix (rawEncryptionCircuit c))).length ≤
        433*(rawLiteralBound c+30)^2 :=
  (NandTM2Framing.circuit_controlDescription_length_le _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (rawEncryptionCircuit_literal_le c) 30) 2))

/-- Actual execution reads all original bits and emits the existing payload. -/
def rawEncryptionOutputsInTime (c : Config) (hc : c.Fits) (pk : PublicKey c)
    (b : Bool) (tape : EncryptionTape c) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (rawEncryptionCircuit c))
      (List.ofFn (rawInput c pk b tape)) (some (List.ofFn (encryptPayload c pk b tape)))
      (rawTimeBound c) where
  steps := NandTM2Framing.totalClock (rawEncryptionCircuit c)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, rawEncryptionCircuit_original c hc] using
      (NandTM2Framing.outputsInExactTime (rawEncryptionCircuit c) (rawInput c pk b tape)).evals_in_steps
  steps_le_m := rawEncryptionCircuit_clock_le c

/-- The same machine is used for every possible public key, not one per key. -/
def compilerRawEncryptionOutputsInTime (p : Compiler.Parameters)
    (pk : PublicKey (Config.ofCompiler p)) (b : Bool) (tape : EncryptionTape (Config.ofCompiler p)) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (rawEncryptionCircuit (Config.ofCompiler p)))
      (List.ofFn (rawInput (Config.ofCompiler p) pk b tape))
      (some (List.ofFn (encryptPayload (Config.ofCompiler p) pk b tape)))
      (rawTimeBound (Config.ofCompiler p)) :=
  rawEncryptionOutputsInTime _ (ofCompiler_fits p) pk b tape

def rawRunOutput (c : Config) (x : Fin (rawLength c) → Bool) : Option (List Bool) :=
  (NandTM2Framing.run (NandTM2Framing.header (rawLength c))
    (NandTM2Framing.suffix (rawEncryptionCircuit c))
    (NandTM2Framing.totalClock (rawEncryptionCircuit c))
    (initList (NandTM2Framing.circuitMachine (rawEncryptionCircuit c)) (List.ofFn x))).map
      (fun st => st.stk .output)

theorem rawRunOutput_eq (c : Config) (x : Fin (rawLength c) → Bool) :
    rawRunOutput c x = some (List.ofFn ((rawEncryptionCircuit c).eval x)) := by
  unfold rawRunOutput
  rw [NandTM2Framing.circuit_run]
  rfl

def rawMachineBits (c : Config) (x : Fin (rawLength c) → Bool) : Payload c :=
  ((rawRunOutput c x).bind (NandTM2.vectorDecode c.payloadLength)).getD (fun _ => false)

theorem rawMachineBits_eq (c : Config) (x : Fin (rawLength c) → Bool) :
    rawMachineBits c x = (rawEncryptionCircuit c).eval x := by
  unfold rawMachineBits
  rw [rawRunOutput_eq]
  change (NandTM2.vectorDecode _ (List.ofFn ((rawEncryptionCircuit c).eval x))).getD _ = _
  rw [NandTM2.vectorDecode_ofFn]
  rfl

theorem rawMachineBits_original (c : Config) (hc : c.Fits) (pk : PublicKey c)
    (b : Bool) (tape : EncryptionTape c) :
    rawMachineBits c (rawInput c pk b tape) = encryptPayload c pk b tape := by
  rw [rawMachineBits_eq, rawEncryptionCircuit_original c hc]

/-- Decoding observes only the genuinely produced ciphertext bits. -/
def machineCiphertext (c : Config) (pk : PublicKey c) (b : Bool) (tape : EncryptionTape c) : Ciphertext c :=
  parsePayloadValues c (rawMachineBits c (rawInput c pk b tape))

theorem machineCiphertext_eq (c : Config) (hc : c.Fits) (pk : PublicKey c)
    (b : Bool) (tape : EncryptionTape c) :
    machineCiphertext c pk b tape = encryptTape c pk b tape := by
  rw [machineCiphertext, rawMachineBits_original c hc]
  exact parsePayloadValues_encode c hc _

/-- Validity of the physically emitted payload is also checked by the old parser. -/
theorem machineCiphertext_parse (c : Config) (hc : c.Fits) (pk : PublicKey c)
    (b : Bool) (tape : EncryptionTape c) :
    parsePayload c (rawMachineBits c (rawInput c pk b tape)) = some (encryptTape c pk b tape) := by
  rw [rawMachineBits_original c hc]
  exact parsePayload_encode c hc _

/-- No additional bias: identical outputs on the same entire original tape space. -/
theorem machineCiphertext_law (c : Config) (hc : c.Fits) (pk : PublicKey c) (b : Bool) :
    (uniform (EncryptionTape c)).map (machineCiphertext c pk b) = ciphertextLaw c pk b := by
  unfold ciphertextLaw
  congr 1
  funext tape
  exact machineCiphertext_eq c hc pk b tape

theorem machinePayload_law (c : Config) (hc : c.Fits) (pk : PublicKey c) (b : Bool) :
    (uniform (EncryptionTape c)).map (fun tape => rawMachineBits c (rawInput c pk b tape)) =
      payloadLaw c pk b := by
  unfold payloadLaw
  congr 1
  funext tape
  exact rawMachineBits_original c hc pk b tape

/-- Even an arbitrary correlated public-key/message/tape law is preserved. -/
theorem machineCiphertext_jointLaw (c : Config) (hc : c.Fits)
    (μ : FiniteRealLaw (PublicKey c × Bool × EncryptionTape c)) :
    μ.map (fun z => machineCiphertext c z.1 z.2.1 z.2.2) =
      μ.map (fun z => encryptTape c z.1 z.2.1 z.2.2) := by
  congr 1
  funext z
  exact machineCiphertext_eq c hc _ _ _

end NuSeal.InnerMatrixEncryptionCircuit

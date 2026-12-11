import Theoretical.Recovery.CountExtractorCircuit
import Theoretical.Circuits.NandTM2FramingResources
import Theoretical.Recovery.PublicExtraction
import Theoretical.Probability.FiniteVariation

set_option backward.isDefEq.respectTransparency false

/-!
# Exact count extraction on an ordinary Boolean TM2

The input tape contains precisely the raw Boolean samples, in row-major order.
The fixed NAND circuit manufactures its own constants from an unrestricted
sample bit, counts each row, and compares both absolute distances. Consequently
its specification holds on every table, including ties, reversed baselines,
and statistically bad estimates. No arithmetic operation is a TM2 instruction.

This file connects the actual six-stack Boolean transition trace to the exact
existing count-extractor law, including the original public extraction test.
Framing literals, callback truth tables, and transition clocks are all charged.
The dimensions are fixed public parameters. Polynomial circuit and finite-
control size do not establish the runtime of a uniform parameter-to-code
compiler, a complete quantum implementation, or whole-reduction QPT admission.
-/
set_option maxHeartbeats 4000000
namespace NuSeal.CountExtractorTM2
open NandArithmetic CountExtractorCircuit Turing Computability FiniteRealLaw

/-- Explicit polynomial bound on all written header, gate, and address bits. -/
def literalBudget (length n : Nat) : Nat :=
  inputs length n + gateBudget length n * (2 * (inputs length n + gateBudget length n) + 3) +
    length * (inputs length n + gateBudget length n + 2) + 3

/-- Complete finite-control serialization, including callback truth tables. -/
def controlBudget (length n : Nat) : Nat := 433 * (literalBudget length n + 30) ^ 2

/-- Both physical raw-bit framing and NAND execution are counted. -/
def timeBudget (length n : Nat) : Nat := 24 * (inputs length n + literalBudget length n) ^ 2

theorem circuit_literalSize_le (length n : Nat) (hn : 0 < n) :
    NandTM2Framing.literalSize (circuit length n hn) ≤ literalBudget length n := by
  simpa only [circuit_gates, literalBudget] using
    NandTM2Framing.literalSize_le (circuit length n hn)

/-- A direct use of the uniform interpreter also pays for its serialized program. -/
theorem circuit_encodedLength_le (length n : Nat) (hn : 0 < n)
    (x : Fin (inputs length n) → Bool) :
    (NandTM2.encodeInput (circuit length n hn) x).length ≤
      inputs length n + literalBudget length n := by
  rw [NandTM2.encodeInput_length]
  exact Nat.add_le_add_left (circuit_literalSize_le length n hn) _

theorem circuit_controlSize_le (length n : Nat) (hn : 0 < n) :
    (NandTM2Framing.controlDescription (NandTM2Framing.header (inputs length n))
      (NandTM2Framing.suffix (circuit length n hn))).length ≤ controlBudget length n := by
  exact (NandTM2Framing.circuit_controlDescription_length_le (circuit length n hn)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (circuit_literalSize_le length n hn) 30) 2))

theorem circuit_clock_le (length n : Nat) (hn : 0 < n) :
    NandTM2Framing.totalClock (circuit length n hn) ≤ timeBudget length n := by
  have h := NandTM2Framing.totalClock_le (circuit length n hn) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (circuit_literalSize_le length n hn) (inputs length n)) 2))

/-- The executing machine has six Boolean stacks, finite control, and only
three scratch register values. The compiled graph lives in measured literals. -/
def machine (length n : Nat) (hn : 0 < n) : FinTM2 :=
  NandTM2Framing.circuitMachine (circuit length n hn)

/-- Exact trace from raw samples to canonical output and cleaned-up work tapes. -/
theorem raw_run (length n : Nat) (hn : 0 < n) (x : Fin (inputs length n) → Bool) :
    NandTM2Framing.run (NandTM2Framing.header (inputs length n))
      (NandTM2Framing.suffix (circuit length n hn))
      (NandTM2Framing.totalClock (circuit length n hn))
      (initList (machine length n hn) (List.ofFn x)) =
        some (haltList (machine length n hn) (List.ofFn (countExtractor (unflatten x)))) := by
  simpa only [circuit_eval, machine] using NandTM2Framing.circuit_run (circuit length n hn) x

/-- Standard mathlib timing certificate, with no good-estimate or pin premise. -/
def rawOutputsInTime (length n : Nat) (hn : 0 < n) (x : Fin (inputs length n) → Bool) :
    TM2OutputsInTime (machine length n hn) (List.ofFn x)
      (some (List.ofFn (countExtractor (unflatten x)))) (timeBudget length n) where
  steps := NandTM2Framing.totalClock (circuit length n hn)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, machine, circuit_eval] using
      (NandTM2Framing.outputsInExactTime (circuit length n hn) x).evals_in_steps
  steps_le_m := circuit_clock_le length n hn

/-- Polynomial time on the ordinary raw-vector codec. Its constant coefficient
openly includes the fixed-public circuit's polynomial literal budget. -/
noncomputable def rawComputableInPolyTime (length n : Nat) (hn : 0 < n) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding (inputs length n)).encode
      (NandTM2.vectorEncoding length).encode
      (fun x => countExtractor (unflatten (length := length) (n := n) x)) where
  tm := machine length n hn
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 24 * (Polynomial.X + Polynomial.C (literalBudget length n)) ^ 2
  outputsFun x := by
    change TM2OutputsInTime (machine length n hn) (List.map id (List.ofFn x))
      (some (List.map id (List.ofFn (countExtractor (unflatten x))))) _
    simpa [NandTM2.vectorEncoding, timeBudget] using rawOutputsInTime length n hn x

/-- Ordinary row-major table encoding; there is no embedded circuit or extra pin. -/
def samplesEncoding (length n : Nat) : Encoding (Fin (length + 2) → Fin n → Bool) Bool where
  encode samples := List.ofFn (flatten samples)
  decode bits := (NandTM2.vectorDecode (inputs length n) bits).map unflatten
  decode_encode samples := by
    rw [NandTM2.vectorDecode_ofFn]
    change some (unflatten (flatten samples)) = some samples
    rw [unflatten_flatten]

@[simp] theorem samplesEncoding_length (length n : Nat)
    (samples : Fin (length + 2) → Fin n → Bool) :
    ((samplesEncoding length n).encode samples).length = (length + 2) * n := by
  simp [samplesEncoding, inputs]

/-- The typed-table interface runs exactly the same raw-tape machine. -/
def outputsInTime (length n : Nat) (hn : 0 < n)
    (samples : Fin (length + 2) → Fin n → Bool) :
    TM2OutputsInTime (machine length n hn) ((samplesEncoding length n).encode samples)
      (some (List.ofFn (countExtractor samples))) (timeBudget length n) := by
  simpa only [samplesEncoding, unflatten_flatten] using
    rawOutputsInTime length n hn (flatten samples)

/-- The certified function is the original exact integer count extractor. -/
noncomputable def computableInPolyTime (length n : Nat) (hn : 0 < n) :
    TM2ComputableInPolyTime (samplesEncoding length n).encode (NandTM2.vectorEncoding length).encode
      (countExtractor (length := length) (n := n)) where
  tm := machine length n hn
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 24 * (Polynomial.X + Polynomial.C (literalBudget length n)) ^ 2
  outputsFun samples := by
    change TM2OutputsInTime (machine length n hn)
      (List.map id ((samplesEncoding length n).encode samples))
      (some (List.map id (List.ofFn (countExtractor samples)))) _
    simpa [samplesEncoding, NandTM2.vectorEncoding, timeBudget] using
      outputsInTime length n hn samples

/-- Observe the actual output stack after the proved number of transitions. -/
def runOutput (length n : Nat) (hn : 0 < n) (x : Fin (inputs length n) → Bool) :
    Option (List Bool) :=
  (NandTM2Framing.run (NandTM2Framing.header (inputs length n))
    (NandTM2Framing.suffix (circuit length n hn))
    (NandTM2Framing.totalClock (circuit length n hn))
    (initList (machine length n hn) (List.ofFn x))).map (fun st => st.stk .output)

/-- Trace observation agrees before any semantic decoding or default is applied. -/
theorem runOutput_eq (length n : Nat) (hn : 0 < n) (x : Fin (inputs length n) → Bool) :
    runOutput length n hn x = some (List.ofFn (countExtractor (unflatten x))) := by
  unfold runOutput
  rw [raw_run]
  rfl

/-- Mathematical observation of the real run, with an unreachable default. -/
def machineCount (length n : Nat) (hn : 0 < n) (x : Fin (inputs length n) → Bool) :
    Fin length → Bool :=
  ((runOutput length n hn x).bind (NandTM2.vectorDecode length)).getD (fun _ => false)

theorem machineCount_eq (length n : Nat) (hn : 0 < n) (x : Fin (inputs length n) → Bool) :
    machineCount length n hn x = countExtractor (unflatten x) := by
  unfold machineCount
  rw [runOutput_eq]
  change (NandTM2.vectorDecode length (List.ofFn (countExtractor (unflatten x)))).getD
    (fun _ => false) = countExtractor (unflatten x)
  rw [NandTM2.vectorDecode_ofFn]
  rfl

/-- The original table, without any normalization or statistical conditioning. -/
theorem machineCount_flatten (length n : Nat) (hn : 0 < n)
    (samples : Fin (length + 2) → Fin n → Bool) :
    machineCount length n hn (flatten samples) = countExtractor samples := by
  rw [machineCount_eq, unflatten_flatten]

/-- Push forward an arbitrary table law through encoding and the actual trace. -/
noncomputable def machineLaw (length n : Nat) (hn : 0 < n)
    (μ : FiniteRealLaw (Fin (length + 2) → Fin n → Bool)) :
    FiniteRealLaw (Fin length → Bool) :=
  (μ.map flatten).map (machineCount length n hn)

/-- Exact equality for every finite input law, including correlated/bad samples. -/
theorem machineLaw_eq (length n : Nat) (hn : 0 < n)
    (μ : FiniteRealLaw (Fin (length + 2) → Fin n → Bool)) :
    machineLaw length n hn μ = μ.map countExtractor := by
  unfold machineLaw
  rw [map_map]
  congr 1
  funext samples
  exact machineCount_flatten length n hn samples

/-- In particular, the existing independent query law is unchanged. -/
theorem machineLaw_fixedKeySamples (length n : Nat) (hn : 0 < n)
    (K : Fin (length + 2) → FiniteRealLaw Bool) :
    machineLaw length n hn (fixedKeySamples K n) = (fixedKeySamples K n).map countExtractor :=
  machineLaw_eq length n hn _

/-- The original public-extraction parameter choice supplies the seed bit. -/
theorem samplesPerQuery_pos (payloadLength witnessLength : Nat) (a0 : ℚ) (kappa : Nat)
    (ha : 0 < a0) (hk : 0 < kappa) :
    0 < PublicExtraction.samplesPerQuery payloadLength witnessLength a0 kappa := by
  exact extractorSampleCount_pos _ _ _ (orientedThreshold_pos _ _ ha) (by omega)

/-- The concrete public parameters admit the same raw-table polynomial-time certificate. -/
noncomputable def publicCountComputableInPolyTime
    (payloadLength witnessLength : Nat) (a0 : ℚ) (kappa : Nat)
    (ha : 0 < a0) (hk : 0 < kappa) :
    TM2ComputableInPolyTime
      (samplesEncoding witnessLength (PublicExtraction.samplesPerQuery payloadLength witnessLength a0 kappa)).encode
      (NandTM2.vectorEncoding witnessLength).encode countExtractor :=
  computableInPolyTime _ _ (samplesPerQuery_pos _ _ _ _ ha hk)

section PublicLaw
variable {Pub Desc Cipher : Type*} [Fintype Pub] [Fintype Desc] [Fintype Cipher]
  {payloadLength witnessLength : Nat}

/-- Replace only deterministic count postprocessing in the original public run. -/
noncomputable def publicRun
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa) (context : Pub × Desc) :
    FiniteRealLaw (PublicExtraction.Witness witnessLength) :=
  machineLaw witnessLength (PublicExtraction.samplesPerQuery payloadLength witnessLength a0 kappa)
    (samplesPerQuery_pos _ _ _ _ ha hk)
    (fixedKeySamples
      (fun i => (E context).queryLaw (nextPowerOfTwo payloadLength) (probes context) (indexedKEQuery i))
      (PublicExtraction.samplesPerQuery payloadLength witnessLength a0 kappa))

omit [Fintype Pub] [Fintype Desc] in
/-- Every context, hence every decoder state and KeyGen branch, has identical law. -/
theorem publicRun_eq
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa) (context : Pub × Desc) :
    publicRun E probes a0 kappa ha hk context = PublicExtraction.run E probes a0 kappa context := by
  exact machineLaw_eq _ _ _ _

/-- H is still run exactly once, then the actual machine handles the count stage. -/
noncomputable def publicExtraction (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa) (p : Pub) :
    FiniteRealLaw (PublicExtraction.Witness witnessLength) :=
  (H p).bind (fun d => publicRun E probes a0 kappa ha hk (p, d))

omit [Fintype Pub] in
theorem publicExtraction_eq (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa) (p : Pub) :
    publicExtraction H E probes a0 kappa ha hk p = PublicExtraction.extraction H E probes a0 kappa p := by
  simp only [publicExtraction, PublicExtraction.extraction, publicRun_eq]

/-- Public verification is unchanged; this is a law identity, not a claim that
H, every query kernel, or the complete test has a quantum runtime certificate. -/
noncomputable def publicTest (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (verify : Pub → PublicExtraction.Witness witnessLength → Bool)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa) : Test Pub := fun p =>
  (publicExtraction H E probes a0 kappa ha hk p).map (verify p)

omit [Fintype Pub] in
theorem publicTest_eq (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (verify : Pub → PublicExtraction.Witness witnessLength → Bool)
    (a0 : ℚ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa) :
    publicTest H E probes verify a0 kappa ha hk = PublicExtraction.test H E probes verify a0 kappa := by
  funext p
  simp only [publicTest, PublicExtraction.test, publicExtraction_eq]
end PublicLaw

/-- Uniform numerical resource bounds in public sample and witness dimensions. -/
theorem circuit_resources (length n : Nat) (hn : 0 < n) :
    (circuit length n hn).gates = gateBudget length n ∧
    NandTM2Framing.literalSize (circuit length n hn) ≤ literalBudget length n ∧
    (NandTM2Framing.controlDescription (NandTM2Framing.header (inputs length n))
      (NandTM2Framing.suffix (circuit length n hn))).length ≤ controlBudget length n ∧
    NandTM2Framing.totalClock (circuit length n hn) ≤ timeBudget length n :=
  ⟨circuit_gates _ _ _, circuit_literalSize_le _ _ _,
    circuit_controlSize_le _ _ _, circuit_clock_le _ _ _⟩

end NuSeal.CountExtractorTM2

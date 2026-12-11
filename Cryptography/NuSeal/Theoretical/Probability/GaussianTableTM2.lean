import Theoretical.Probability.GaussianTableCircuit
import Theoretical.Probability.ModuloSamplerTable

set_option backward.isDefEq.respectTransparency false

/-!
# The original finite Gaussian table sampler on an ordinary Boolean TM2

The raw input is exactly the original noise tape. A single shared NAND
long-division stage computes its rank; cumulative comparisons and a binary
count select the original table index. All constants belong to a fixed public
compiled graph. The transition trace writes those literals and returns the
canonical table-index bits. Uniform rational/Taylor table generation and a
whole-reduction QPT admission are separate obligations.
-/
set_option maxHeartbeats 4000000
namespace NuSeal.GaussianTableTM2
open NandArithmetic InnerMatrixScheme Turing Computability FiniteRealLaw

attribute [local irreducible] Config.tableEntries Config.noiseWidth

/-- The actual rank width, without enumerating the rank space. -/
def rankWidth (c : Config) : Nat := (tableTotal c).log2 + 1

theorem rankWidth_fit (c : Config) : tableTotal c < 2 ^ rankWidth c :=
  ModuloSampler.tableTotal_lt_two_pow_bitLength c

theorem noiseWidth_pos (c : Config) : 0 < c.noiseWidth := by
  unfold Config.noiseWidth
  omega

/-- An existing raw bit generates constants; no pin or program is in the input. -/
def circuit (c : Config) : Circuit c.noiseWidth c.tableEntries :=
  Circuit.castWidth (show (tableList c).length = c.tableEntries from List.length_ofFn)
    (GaussianTableCircuit.samplerCircuit (⟨0, noiseWidth_pos c⟩ : Fin c.noiseWidth)
      (rankWidth c) (tableList c))

attribute [local irreducible] circuit

/-- The emitted word is the canonical binary representation of the original index. -/
def noiseIndexBits (c : Config) (tape : NoiseTape c) : Fin c.tableEntries → Bool :=
  KEStatementEncoding.encodeNat c.tableEntries (sampleNoiseIndex c tape).val

theorem circuit_value (c : Config) (tape : NoiseTape c) :
    wordValue ((circuit c).eval tape) = (sampleNoiseIndex c tape).val := by
  rw [circuit, Circuit.castWidth_value]
  exact GaussianTableCircuit.samplerCircuit_value _ _ _ (tableTotal_pos c) (rankWidth_fit c) tape

theorem circuit_eval (c : Config) (tape : NoiseTape c) :
    (circuit c).eval tape = noiseIndexBits c tape := by
  rw [← KEStatementEncoding.encodeNat_decodeNat ((circuit c).eval tape),
    KEStatementEncoding.decodeNat_eq_wordValue, circuit_value]
  rfl

/-- Reject out-of-range index words; every emitted word passes this test. -/
def decodeIndex (k : Nat) (bits : Fin k → Bool) : Option (Fin k) :=
  if h : wordValue bits < k then some ⟨wordValue bits, h⟩ else none

theorem decodeIndex_encode (k : Nat) (j : Fin k) :
    decodeIndex k (KEStatementEncoding.encodeNat k j.val) = some j := by
  have hv : wordValue (KEStatementEncoding.encodeNat k j.val) = j.val := by
    rw [← KEStatementEncoding.decodeNat_eq_wordValue,
      KEStatementEncoding.decodeNat_encodeNat,
      Nat.mod_eq_of_lt (j.isLt.trans (Nat.lt_two_pow_self))]
  simp only [decodeIndex, hv, j.isLt, dite_true]

attribute [local irreducible] decodeIndex

/-- Standard finite encoding for an index in a fixed finite table. -/
def indexEncoding (k : Nat) : Encoding (Fin k) Bool where
  encode j := List.ofFn (KEStatementEncoding.encodeNat k j.val)
  decode bits := (NandTM2.vectorDecode k bits).bind (decodeIndex k)
  decode_encode j := by
    rw [NandTM2.vectorDecode_ofFn]
    exact decodeIndex_encode k j

/-- Specialize the canonical index encoding to the original table. -/
def noiseIndexEncoding (c : Config) : Encoding (Fin c.tableEntries) Bool :=
  indexEncoding c.tableEntries


/-- Exact gates, including one shared modulo stage and all threshold comparisons. -/
def gateBudget (c : Config) : Nat :=
  ModuloSamplerTM2.gateBudget c.noiseWidth (rankWidth c) + 3 +
    c.tableEntries * (1 + 20 * rankWidth c) +
    19 * (c.tableEntries * (c.tableEntries - 1) / 2)

@[simp] theorem circuit_gates (c : Config) : (circuit c).gates = gateBudget c := by
  simp only [circuit, Circuit.gates_castWidth, GaussianTableCircuit.samplerCircuit_gates,
    tableList, List.length_ofFn, gateBudget]

/-- Serialization includes every gate, address and output wire. -/
def literalBudget (c : Config) : Nat :=
  c.noiseWidth + gateBudget c * (2 * (c.noiseWidth + gateBudget c) + 3) +
    c.tableEntries * (c.noiseWidth + gateBudget c + 2) + 3

def timeBudget (c : Config) : Nat := 24 * (c.noiseWidth + literalBudget c) ^ 2

theorem circuit_literalSize_le (c : Config) :
    NandTM2Framing.literalSize (circuit c) ≤ literalBudget c := by
  simpa only [literalBudget, circuit_gates] using NandTM2Framing.literalSize_le (circuit c)

theorem circuit_clock_le (c : Config) :
    NandTM2Framing.totalClock (circuit c) ≤ timeBudget c := by
  have h := NandTM2Framing.totalClock_le (circuit c) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (circuit_literalSize_le c) c.noiseWidth) 2))

/-- This is the finite-control six-stack Boolean machine, with ordinary raw input. -/
def machine (c : Config) : FinTM2 := NandTM2Framing.circuitMachine (circuit c)

/-- The actual transition trace halts with the canonical original table index. -/
theorem raw_run (c : Config) (tape : NoiseTape c) :
    NandTM2Framing.run (NandTM2Framing.header c.noiseWidth)
      (NandTM2Framing.suffix (circuit c)) (NandTM2Framing.totalClock (circuit c))
      (initList (machine c) (List.ofFn tape)) =
        some (haltList (machine c) ((noiseIndexEncoding c).encode (sampleNoiseIndex c tape))) := by
  simpa only [machine, circuit_eval, noiseIndexEncoding, indexEncoding, noiseIndexBits] using
    NandTM2Framing.circuit_run (circuit c) tape

/-- Standard timed certificate for the original sampler function. -/
def outputsInTime (c : Config) (tape : NoiseTape c) :
    TM2OutputsInTime (machine c) (List.ofFn tape)
      (some ((noiseIndexEncoding c).encode (sampleNoiseIndex c tape))) (timeBudget c) where
  steps := NandTM2Framing.totalClock (circuit c)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, machine, circuit_eval,
      noiseIndexEncoding, indexEncoding, noiseIndexBits] using
      (NandTM2Framing.outputsInExactTime (circuit c) tape).evals_in_steps
  steps_le_m := circuit_clock_le c

/-- Fixed-public-parameter polynomial time, with the literal cost visible. -/
noncomputable def computableInPolyTime (c : Config) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding c.noiseWidth).encode
      (noiseIndexEncoding c).encode (sampleNoiseIndex c) where
  tm := machine c
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 24 * (Polynomial.X + Polynomial.C (literalBudget c)) ^ 2
  outputsFun tape := by
    change TM2OutputsInTime (machine c) (List.map id (List.ofFn tape))
      (some (List.map id ((noiseIndexEncoding c).encode (sampleNoiseIndex c tape)))) _
    simpa only [NandTM2.vectorEncoding, List.map_id, List.length_ofFn, timeBudget,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X] using outputsInTime c tape

/-- Read the actual stopped output stack, before any mathematical decoding. -/
def runOutput (c : Config) (tape : NoiseTape c) : Option (List Bool) :=
  (NandTM2Framing.run (NandTM2Framing.header c.noiseWidth)
    (NandTM2Framing.suffix (circuit c)) (NandTM2Framing.totalClock (circuit c))
    (initList (machine c) (List.ofFn tape))).map (fun st => st.stk .output)

/-- Observing the output stack of a stopped framed circuit run. -/
theorem observed_circuit_run {n k : Nat} (C : Circuit n k) (x : Fin n → Bool) :
    (NandTM2Framing.run (NandTM2Framing.header n) (NandTM2Framing.suffix C)
      (NandTM2Framing.totalClock C)
      (initList (NandTM2Framing.circuitMachine C) (List.ofFn x))).map
        (fun st => st.stk .output) = some (List.ofFn (C.eval x)) := by
  rw [NandTM2Framing.circuit_run]
  rfl

theorem runOutput_eq (c : Config) (tape : NoiseTape c) :
    runOutput c tape = some (List.ofFn (noiseIndexBits c tape)) :=
  (observed_circuit_run (circuit c) tape).trans
    (congrArg (fun bits => some (List.ofFn bits)) (circuit_eval c tape))

/-- Mathematical observation of the real output; failure/default is unreachable. -/
def machineNoiseIndex (c : Config) (tape : NoiseTape c) : Fin c.tableEntries :=
  ((runOutput c tape).bind (noiseIndexEncoding c).decode).getD (tableCenter c)

attribute [local irreducible] runOutput machineNoiseIndex

/-- Canonical words have no failure branch in the standard finite codec. -/
theorem decoded_index_word (k : Nat) (j default : Fin k) :
    ((some (List.ofFn (KEStatementEncoding.encodeNat k j.val))).bind
      (indexEncoding k).decode).getD default = j := by
  change ((indexEncoding k).decode ((indexEncoding k).encode j)).getD default = j
  rw [(indexEncoding k).decode_encode]
  rfl

theorem machineNoiseIndex_eq (c : Config) (tape : NoiseTape c) :
    machineNoiseIndex c tape = sampleNoiseIndex c tape := by
  unfold machineNoiseIndex
  exact (congrArg (fun out => (out.bind (noiseIndexEncoding c).decode).getD (tableCenter c))
    (runOutput_eq c tape)).trans
      (decoded_index_word c.tableEntries (sampleNoiseIndex c tape) (tableCenter c))

/-- Same complete original fair-bit tape space, observed through the actual trace. -/
noncomputable def machineNoiseIndexLaw (c : Config) : FiniteRealLaw (Fin c.tableEntries) :=
  (uniform (NoiseTape c)).map (machineNoiseIndex c)

theorem machineNoiseIndexLaw_eq (c : Config) : machineNoiseIndexLaw c = noiseIndexLaw c := by
  unfold machineNoiseIndexLaw noiseIndexLaw
  congr 1
  funext tape
  exact machineNoiseIndex_eq c tape

/-- Integer observation of an index output, not a further arithmetic machine stage. -/
def machineNoise (c : Config) (tape : NoiseTape c) : Int :=
  tableInteger c (machineNoiseIndex c tape)

theorem machineNoise_eq (c : Config) (tape : NoiseTape c) :
    machineNoise c tape = sampleNoise c tape := by
  rw [machineNoise, machineNoiseIndex_eq]
  rfl

/-- Original modulo-to-normalized-table error bound transfers without extra error. -/
theorem machineNoiseIndexLaw_slack_bound (c : Config) :
    totalVariation (machineNoiseIndexLaw c) (ModuloSampler.uniformTableLaw c) ≤
      ((2 : ℝ) ^ (8 * c.n + 2))⁻¹ := by
  rw [machineNoiseIndexLaw_eq]
  exact ModuloSampler.noiseIndexLaw_slack_bound c

/-- No primality, fresh noise assumption or fit premise is added at compilation. -/
noncomputable def compilerComputableInPolyTime (p : Compiler.Parameters) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding (Config.ofCompiler p).noiseWidth).encode
      (noiseIndexEncoding (Config.ofCompiler p)).encode (sampleNoiseIndex (Config.ofCompiler p)) :=
  computableInPolyTime _

end NuSeal.GaussianTableTM2

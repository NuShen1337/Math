import Theoretical.Source.CountVerifierCircuit
import Theoretical.Circuits.ConcreteFramedVerifierTM2
import Theoretical.Recovery.CountExtractorTM2

set_option backward.isDefEq.respectTransparency false

/-!
# Actual raw-input TM2 for the final deterministic count-and-verify stage

All input bits are ordinary data. The six-stack Boolean TM2 physically writes
its framed program, counts all rows, verifies the extracted witness against raw
xi, and halts with precisely one Boolean. Full control includes the start label
and all finite callback truth tables. These fixed-public-parameter certificates
do not cover query generation, sampling, a quantum backend, or uniform compilation.
-/
namespace NuSeal.CountVerifierTM2
open NandArithmetic KEStatementEncoding CountVerifierCircuit Turing Computability FiniteRealLaw

/-- Polynomial literal bound with the single final output bit charged. -/
def literalBudget (p : Layout) (κ n : Nat) : Nat :=
  inputs p κ n + gateBudget p κ n * (2 * (inputs p κ n + gateBudget p κ n) + 3) +
    (inputs p κ n + gateBudget p κ n + 2) + 3

def controlBudget (p : Layout) (κ n : Nat) : Nat := 434 * (literalBudget p κ n + 30)^2

def timeBudget (p : Layout) (κ n : Nat) : Nat := 24 * (inputs p κ n + literalBudget p κ n)^2

theorem circuit_literalSize_le (p : Layout) (κ n : Nat) (hn : 0 < n) :
    NandTM2Framing.literalSize (circuit p κ n hn) ≤ literalBudget p κ n := by
  have h := NandTM2Framing.literalSize_le (circuit p κ n hn)
  have hg := circuit_gates_le p κ n hn
  have hm : (circuit p κ n hn).gates * (2 * (inputs p κ n + (circuit p κ n hn).gates) + 3) ≤
      gateBudget p κ n * (2 * (inputs p κ n + gateBudget p κ n) + 3) :=
    Nat.mul_le_mul hg (by omega)
  simp only [Nat.one_mul] at h
  unfold literalBudget
  omega

theorem circuit_encodedLength_le (p : Layout) (κ n : Nat) (hn : 0 < n)
    (x : Fin (inputs p κ n) → Bool) :
    (NandTM2.encodeInput (circuit p κ n hn) x).length ≤ inputs p κ n + literalBudget p κ n := by
  rw [NandTM2.encodeInput_length]
  exact Nat.add_le_add_left (circuit_literalSize_le p κ n hn) _

/-- Includes the start-label code, statement rows, and all callback truth tables. -/
theorem circuit_controlSize_le (p : Layout) (κ n : Nat) (hn : 0 < n) :
    (ConcreteFramedVerifierTM2.controlBits (circuit p κ n hn)).length ≤ controlBudget p κ n := by
  exact (ConcreteFramedVerifierTM2.controlBits_bound (circuit p κ n hn)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (circuit_literalSize_le p κ n hn) 30) 2))

theorem circuit_clock_le (p : Layout) (κ n : Nat) (hn : 0 < n) :
    NandTM2Framing.totalClock (circuit p κ n hn) ≤ timeBudget p κ n := by
  have h := NandTM2Framing.totalClock_le (circuit p κ n hn) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (circuit_literalSize_le p κ n hn) (inputs p κ n)) 2))

def machine (p : Layout) (κ n : Nat) (hn : 0 < n) : FinTM2 :=
  NandTM2Framing.circuitMachine (circuit p κ n hn)

/-- Exact standard-machine transitions, starting from raw bits and ending with
one result bit and canonical cleaned work tapes. -/
theorem raw_run (p : Layout) (κ n : Nat) (hn : 0 < n) (x : Fin (inputs p κ n) → Bool) :
    NandTM2Framing.run (NandTM2Framing.header (inputs p κ n))
      (NandTM2Framing.suffix (circuit p κ n hn))
      (NandTM2Framing.totalClock (circuit p κ n hn))
      (initList (machine p κ n hn) (List.ofFn x)) =
        some (haltList (machine p κ n hn) [rawR_KE p (statement p x) (countExtractor (samples p x))]) := by
  have h := NandTM2Framing.circuit_run (circuit p κ n hn) x
  simpa only [machine, List.ofFn_succ, List.ofFn_zero, circuit_eval] using h

def rawOutputsInTime (p : Layout) (κ n : Nat) (hn : 0 < n) (x : Fin (inputs p κ n) → Bool) :
    TM2OutputsInTime (machine p κ n hn) (List.ofFn x)
      (some [rawR_KE p (statement p x) (countExtractor (samples p x))]) (timeBudget p κ n) where
  steps := NandTM2Framing.totalClock (circuit p κ n hn)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, machine, List.ofFn_succ, List.ofFn_zero, circuit_eval] using
      (NandTM2Framing.outputsInExactTime (circuit p κ n hn) x).evals_in_steps
  steps_le_m := circuit_clock_le p κ n hn

/-- One ordinary raw-input certificate: neither a pinned input nor an encoded
circuit is supplied for free. The fixed circuit's literal bound is explicit. -/
noncomputable def rawComputableInPolyTime (p : Layout) (κ n : Nat) (hn : 0 < n) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding (inputs p κ n)).encode
      (NandTM2.vectorEncoding 1).encode
      (fun x => fun _ => rawR_KE p (statement p x) (countExtractor (samples p x))) where
  tm := machine p κ n hn
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 24 * (Polynomial.X + Polynomial.C (literalBudget p κ n))^2
  outputsFun x := by
    change TM2OutputsInTime (machine p κ n hn) (List.map id (List.ofFn x))
      (some (List.map id (List.ofFn (fun _ : Fin 1 =>
        rawR_KE p (statement p x) (countExtractor (samples p x)))))) _
    simpa [NandTM2.vectorEncoding, timeBudget, List.ofFn_succ, List.ofFn_zero] using
      rawOutputsInTime p κ n hn x

/-- The exact same machine on unchanged typed xi and sample-table inputs. -/
def outputsInTime (p : Layout) {κ n : Nat} (hn : 0 < n)
    (xi : StatementBits κ) (table : Samples p n) :
    TM2OutputsInTime (machine p κ n hn) (List.ofFn (rawInputs p xi table))
      (some [rawR_KE p xi (countExtractor table)]) (timeBudget p κ n) := by
  simpa only [statement_rawInputs, samples_rawInputs] using
    rawOutputsInTime p κ n hn (rawInputs p xi table)

/-- Observe the real final output stack before any decoding/default operation. -/
def runOutput (p : Layout) (κ n : Nat) (hn : 0 < n) (x : Fin (inputs p κ n) → Bool) :
    Option (List Bool) :=
  (NandTM2Framing.run (NandTM2Framing.header (inputs p κ n))
    (NandTM2Framing.suffix (circuit p κ n hn))
    (NandTM2Framing.totalClock (circuit p κ n hn))
    (initList (machine p κ n hn) (List.ofFn x))).map (fun st => st.stk .output)

theorem runOutput_eq (p : Layout) (κ n : Nat) (hn : 0 < n) (x : Fin (inputs p κ n) → Bool) :
    runOutput p κ n hn x = some [rawR_KE p (statement p x) (countExtractor (samples p x))] := by
  unfold runOutput
  rw [raw_run]
  rfl

/-- A mathematical observation of the actual trace; default is unreachable. -/
def machineDecision (p : Layout) (κ n : Nat) (hn : 0 < n)
    (x : Fin (inputs p κ n) → Bool) : Bool :=
  ((runOutput p κ n hn x).bind List.head?).getD false

theorem machineDecision_eq (p : Layout) (κ n : Nat) (hn : 0 < n)
    (x : Fin (inputs p κ n) → Bool) :
    machineDecision p κ n hn x = rawR_KE p (statement p x) (countExtractor (samples p x)) := by
  unfold machineDecision
  rw [runOutput_eq]
  rfl

theorem machineDecision_rawInputs (p : Layout) {κ n : Nat} (hn : 0 < n)
    (xi : StatementBits κ) (table : Samples p n) :
    machineDecision p κ n hn (rawInputs p xi table) = rawR_KE p xi (countExtractor table) := by
  rw [machineDecision_eq, statement_rawInputs, samples_rawInputs]

/-- Uniform numerical resource bounds, including complete serialized control. -/
theorem circuit_resources (p : Layout) (κ n : Nat) (hn : 0 < n) :
    (circuit p κ n hn).gates ≤ gateBudget p κ n ∧
    NandTM2Framing.literalSize (circuit p κ n hn) ≤ literalBudget p κ n ∧
    (ConcreteFramedVerifierTM2.controlBits (circuit p κ n hn)).length ≤ controlBudget p κ n ∧
    NandTM2Framing.totalClock (circuit p κ n hn) ≤ timeBudget p κ n :=
  ⟨circuit_gates_le _ _ _ _, circuit_literalSize_le _ _ _ _,
    circuit_controlSize_le _ _ _ _, circuit_clock_le _ _ _ _⟩

end NuSeal.CountVerifierTM2

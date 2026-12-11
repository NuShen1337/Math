import Theoretical.Witness.QuantumOracleCircuitModel
import Mathlib.Computability.PartrecCode

namespace NPOracle.OracleDiagonal.UniformQuantumCircuit

open QuantumQuery.GateCircuit QuantumOracleCircuit
open Nat.Partrec (Code)

abbrev WireCode := List (Nat × Nat)
abbrev GateCode := Nat × WireCode
abbrev BatchCode := Nat × Nat × WireCode × Option Nat × List GateCode
abbrev CircuitCode := Nat × List Bool × List GateCode × List BatchCode × Option Nat

def readOrder (wires : Nat) : WireCode → Option (Equiv.Perm (Fin wires))
  | [] => some (Equiv.refl _)
  | (a, b) :: rest => do
    if h : a < wires ∧ b < wires then
      let remaining ← readOrder wires rest
      pure ((Equiv.swap ⟨a, h.1⟩ ⟨b, h.2⟩).trans remaining)
    else none

variable {G V C : Type}

def readGate [Encodable G] (library : Library G) (wires : Nat) (raw : GateCode) :
    Option (Call library wires) := do
  let symbol : G ← Encodable.decode raw.1
  let order ← readOrder wires raw.2
  if h : library.arity symbol ≤ wires then some ⟨symbol, order, h⟩ else none

def readKind [Encodable V] : Option Nat → Option (QueryKind V)
  | none => some .direct
  | some n => (Encodable.decode n).map QueryKind.verifier

def readBatch [Encodable G] [Encodable V] (library : Library G) (wires : Nat) (raw : BatchCode) :
    Option (Stage library V wires) := do
  let (width, bits, placement, query, gateCodes) := raw
  if fits : width * bits + width ≤ wires then
    let order ← readOrder wires placement
    let kind ← readKind query
    let gates ← gateCodes.mapM (readGate library wires)
    pure ⟨⟨width, bits, fits, order⟩, kind, gates⟩
  else none

def readOutput (wires : Nat) : Option Nat → Option (Option (Fin wires))
  | none => some none
  | some i => if h : i < wires then some (some ⟨i, h⟩) else none

def readCircuit [Encodable G] [Encodable V] (library : Library G) (raw : CircuitCode) :
    Option ((wires : Nat) × Program library V wires) := do
  let (wires, input, prepare, stages, output) := raw
  if inputSize : input.length = wires then
    let initial : Bits wires := fun i => input[i.val]'(by rw [inputSize]; exact i.isLt)
    let before ← prepare.mapM (readGate library wires)
    let blocks ← stages.mapM (readBatch library wires)
    let read ← readOutput wires output
    pure ⟨wires, ⟨initial, before, blocks, read⟩⟩
  else none

def emptyCircuit (library : Library G) : (wires : Nat) × Program library V wires :=
  ⟨0, ⟨Fin.elim0, [], [], none⟩⟩

/-- A generator is a single natural-number program independent of the oracle.
Its output is decoded into a finite circuit. A missing or malformed result is
interpreted as an empty circuit. Adequate circuit descriptions are total and
decode successfully, so that convention has no effect on their runs. -/
noncomputable def circuitAt [Encodable G] [Encodable V] (library : Library G) (generator : Code) (q : Nat) :
    (wires : Nat) × Program library V wires := by
  classical
  exact (((generator.eval q).toOption.bind (Encodable.decode : Nat → Option CircuitCode)).bind
    (readCircuit library)).getD (emptyCircuit library)

def TotalCircuitCode [Encodable G] [Encodable V] (library : Library G) (generator : Code) : Prop :=
  ∀ q, ∃ (number : Nat) (raw : CircuitCode) (circuit : (wires : Nat) × Program library V wires),
    number ∈ generator.eval q ∧ Encodable.decode number = some raw ∧ readCircuit library raw = some circuit

noncomputable def PolynomialResources [Encodable G] [Encodable V] (library : Library G)
    (verifiers : VerifierLibrary V C) (generator : Code) : Prop :=
  ∃ exponent cutoff : Nat, ∀ q ≥ cutoff,
    let description : (wires : Nat) × Program library V wires := circuitAt library generator q
    let p := description.2
    description.1 ≤ (q + 1) ^ exponent ∧
      p.gateCount ≤ (q + 1) ^ exponent ∧ p.stages.length ≤ (q + 1) ^ exponent ∧
        ∀ t < p.stages.length,
          (p.stage t).budget verifiers ≤ (q + 1) ^ exponent ∧ (p.stage t).clock verifiers ≤ (q + 1) ^ exponent

noncomputable def SublogRounds [Encodable G] [Encodable V] (library : Library G) (generator : Code) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ cutoff : Nat, ∀ q ≥ cutoff,
    let description : (wires : Nat) × Program library V wires := circuitAt library generator q
    (description.2.paidRounds : ℝ) * Real.log ((q : ℝ) + 1) ≤ δ * (q : ℝ)

noncomputable def score [Encodable G] [Encodable V] (library : Library G)
    (verifiers : VerifierLibrary V C) (generator : Code) (q : Nat) (O : Oracle) : ℝ :=
  (circuitAt library generator q).2.score verifiers q O

end NPOracle.OracleDiagonal.UniformQuantumCircuit

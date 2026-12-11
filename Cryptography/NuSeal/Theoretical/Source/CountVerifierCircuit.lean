import Theoretical.Recovery.CountExtractorCircuit
import Theoretical.Circuits.KERelationCircuit

/-!
# One raw-input NAND graph for exact count extraction and public verification

The input is an arbitrary raw statement followed by the complete sample table.
The actual count circuit is included once, followed by the actual raw KE relation
circuit. Both relation pins are synthesized from an unrestricted sample bit.
No input pin, canonicality, successful estimate, or semantic good event is assumed.
The graph starts after sampling: query control, quantum execution, and efficient
uniform generation of this fixed-public-parameter syntax remain separate.
-/
namespace NuSeal.CountVerifierCircuit
open NandArithmetic KEStatementEncoding

abbrev witnessLength (p : Layout) := KEWitnessEncoding.witnessLength p.coefficients p.radius
abbrev sampleInputs (p : Layout) (n : Nat) := CountExtractorCircuit.inputs (witnessLength p) n
abbrev inputs (p : Layout) (κ n : Nat) := κ + sampleInputs p n
abbrev Samples (p : Layout) (n : Nat) := Fin (witnessLength p + 2) → Fin n → Bool

def statementSlot (p : Layout) (n : Nat) {κ : Nat} (i : Fin κ) : Fin (inputs p κ n) :=
  i.castAdd (sampleInputs p n)
def sampleSlot (p : Layout) (κ n : Nat) (i : Fin (sampleInputs p n)) : Fin (inputs p κ n) :=
  i.natAdd κ

def statement (p : Layout) {κ n : Nat} (x : Fin (inputs p κ n) → Bool) : StatementBits κ :=
  x ∘ statementSlot p n
def sampleBits (p : Layout) {κ n : Nat} (x : Fin (inputs p κ n) → Bool) :
    Fin (sampleInputs p n) → Bool := x ∘ sampleSlot p κ n
def samples (p : Layout) {κ n : Nat} (x : Fin (inputs p κ n) → Bool) : Samples p n :=
  CountExtractorCircuit.unflatten (sampleBits p x)

def rawInputs (p : Layout) {κ n : Nat} (xi : StatementBits κ) (table : Samples p n) :
    Fin (inputs p κ n) → Bool := Fin.append xi (CountExtractorCircuit.flatten table)

@[simp] theorem statement_rawInputs (p : Layout) {κ n : Nat}
    (xi : StatementBits κ) (table : Samples p n) : statement p (rawInputs p xi table) = xi := by
  funext i
  simp [statement, rawInputs, statementSlot]

@[simp] theorem sampleBits_rawInputs (p : Layout) {κ n : Nat}
    (xi : StatementBits κ) (table : Samples p n) :
    sampleBits p (rawInputs p xi table) = CountExtractorCircuit.flatten table := by
  funext i
  simp [sampleBits, rawInputs, sampleSlot]

@[simp] theorem samples_rawInputs (p : Layout) {κ n : Nat}
    (xi : StatementBits κ) (table : Samples p n) : samples p (rawInputs p xi table) = table := by
  rw [samples, sampleBits_rawInputs, CountExtractorCircuit.unflatten_flatten]

/-- Select raw xi and run the original exact count DAG once. Synthesize the two
relation pins by three NAND gates on a genuine, unrestricted input sample. -/
def verifierInputs (p : Layout) (κ n : Nat) (hn : 0 < n) :
    Circuit (inputs p κ n) (KERelationCircuit.inputs p κ) :=
  (Circuit.select (statementSlot p n)).fanout
    (((CountExtractorCircuit.circuit (witnessLength p) n hn).relabel (sampleSlot p κ n)).fanout
      (KESelectorCircuit.constants
        (sampleSlot p κ n (CountExtractorCircuit.seed (witnessLength p) n hn))))

theorem verifierInputs_eval (p : Layout) (κ n : Nat) (hn : 0 < n)
    (x : Fin (inputs p κ n) → Bool) :
    (verifierInputs p κ n hn).eval x =
      KERelationCircuit.rawInputs p (statement p x) (countExtractor (samples p x)) := by
  simp only [verifierInputs, Circuit.eval_fanout, Circuit.eval_select, Circuit.eval_relabel,
    CountExtractorCircuit.circuit_eval, KESelectorCircuit.constants_eval]
  rfl

/-- The final deterministic public test, with no serialized program in the input. -/
def circuit (p : Layout) (κ n : Nat) (hn : 0 < n) : Circuit (inputs p κ n) 1 :=
  (verifierInputs p κ n hn).comp (KERelationCircuit.relationCircuit p κ)

/-- Total correctness on every ordinary bit vector, even malformed statements
and tied, equal, reversed, or statistically bad sample tables. -/
theorem circuit_eval (p : Layout) (κ n : Nat) (hn : 0 < n)
    (x : Fin (inputs p κ n) → Bool) :
    (circuit p κ n hn).eval x 0 = rawR_KE p (statement p x) (countExtractor (samples p x)) := by
  rw [circuit, Circuit.eval_comp, verifierInputs_eval, KERelationCircuit.relationCircuit_eval]

/-- The specification uses the unchanged raw statement and original complete table. -/
theorem circuit_rawInputs_eval (p : Layout) {κ n : Nat} (hn : 0 < n)
    (xi : StatementBits κ) (table : Samples p n) :
    (circuit p κ n hn).eval (rawInputs p xi table) 0 = rawR_KE p xi (countExtractor table) := by
  rw [circuit_eval, statement_rawInputs, samples_rawInputs]

/-- Exact compositional gate count, including both independent constant syntheses. -/
theorem circuit_gates (p : Layout) (κ n : Nat) (hn : 0 < n) :
    (circuit p κ n hn).gates = CountExtractorCircuit.gateBudget (witnessLength p) n + 3 +
      (KERelationCircuit.relationCircuit p κ).gates := by
  simp only [circuit, verifierInputs, Circuit.gates_comp, Circuit.gates_fanout,
    Circuit.gates_select, Circuit.gates_relabel, CountExtractorCircuit.circuit_gates,
    KESelectorCircuit.constants_gates, Nat.zero_add]

/-- Closed polynomial in witness/sample dimensions and the existing raw-relation
public parameters; it does not enumerate a truth table. -/
def gateBudget (p : Layout) (κ n : Nat) : Nat :=
  CountExtractorCircuit.gateBudget (witnessLength p) n + 3 +
    KERelationCircuit.gatePolynomial p.rows p.coefficients (fieldWidth p)
      (SourceEncoding.magnitudeWidth p.radius) κ

theorem circuit_gates_le (p : Layout) (κ n : Nat) (hn : 0 < n) :
    (circuit p κ n hn).gates ≤ gateBudget p κ n := by
  rw [circuit_gates]
  exact Nat.add_le_add_left (KERelationCircuit.relationCircuit_polynomial_bound p κ) _

end NuSeal.CountVerifierCircuit

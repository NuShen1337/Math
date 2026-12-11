import Theoretical.Circuits.KESelectorCircuit
import Theoretical.Circuits.KERelationCircuit

/-! # The concrete C_KE graph for arbitrary padded raw statements -/
namespace NuSeal.KESelectorCircuit
open NandArithmetic KEStatementEncoding

abbrev witnessLength (p : Layout) := KEWitnessEncoding.witnessLength p.coefficients p.radius

/-- The fixed graph has no statement, witness, message or probe value as a parameter. -/
def C_KE (p : Layout) (κ : Nat) : Circuit (inputs κ (witnessLength p)) 2 :=
  selectorCircuit (KERelationCircuit.relationCircuit p κ)

@[simp] theorem relation_verifierFunction (p : Layout) (κ : Nat) :
    verifierFunction (KERelationCircuit.relationCircuit p κ) = rawR_KE p := by
  funext s w
  exact KERelationCircuit.relationCircuit_eval p s w

/-- Exact output bits on every raw input, including every malformed statement. -/
theorem C_KE_eval (p : Layout) (κ : Nat) (x : Bits (inputs κ (witnessLength p))) :
    (C_KE p κ).eval x = encodeOutput (KE.totalKEFunction (rawR_KE p) x) := by
  rw [C_KE, selectorCircuit_eval, relation_verifierFunction]

/-- Every actual graph result is a canonical Option-Bool encoding. -/
theorem C_KE_canonical (p : Layout) (κ : Nat) (x : Bits (inputs κ (witnessLength p))) :
    encodeOutput (parseOutput ((C_KE p κ).eval x)) = (C_KE p κ).eval x := by
  rw [C_KE_eval, parseOutput_encode]

/-- The actual executable graph evaluator used by the KE endpoint theorem. -/
def evaluate {n : Nat} (c : Circuit n 2) (x : Bits n) : Option Bool := parseOutput (c.eval x)

/-- Discharges `hgraph` in `KE.exists_common_query_endpoints` without a
correctness hypothesis about an unspecified circuit. -/
theorem C_KE_hgraph (p : Layout) (κ : Nat) :
    evaluate (C_KE p κ) = KE.totalKEFunction (rawR_KE p) := by
  funext x
  rw [evaluate, C_KE_eval, parseOutput_encode]

/-- One and the same circuit serves both baseline messages and every bit probe. -/
theorem C_KE_query (p : Layout) (κ : Nat)
    (w : Bits (witnessLength p)) (s : Bits κ) (q : KE.Query (witnessLength p)) :
    evaluate (C_KE p κ) (KE.joinInput w (KE.queryKnownInput s q)) =
      KE.queryOutput (rawR_KE p s) w q := by
  rw [C_KE_hgraph, KE.totalKEFunction_query]

/-- Full probes have the original conditional semantics for either message bit. -/
theorem C_KE_all_probes (p : Layout) (κ : Nat)
    (w : Bits (witnessLength p)) (s : Bits κ) (μ : Bool) (y : Bits (witnessLength p)) :
    evaluate (C_KE p κ) (KE.joinInput w (KE.knownInput s μ y)) =
      if rawR_KE p s w then some (if y = (fun _ => false) then μ else KE.parity w y) else none := by
  rw [C_KE_hgraph, KE.totalKEFunction_join]
  rfl

/-- In particular, changing a message bit cannot change a nonzero-probe answer. -/
theorem C_KE_nonzero_probe (p : Layout) (κ : Nat)
    (w : Bits (witnessLength p)) (s : Bits κ) (μ : Bool) (y : Bits (witnessLength p))
    (hv : rawR_KE p s w = true) (hy : y ≠ (fun _ => false)) :
    evaluate (C_KE p κ) (KE.joinInput w (KE.knownInput s μ y)) = some (KE.parity w y) := by
  rw [C_KE_all_probes]
  simp [hv, hy]

/-- Honest Boolean validity rejects to 00, never the noncanonical 01. -/
theorem C_KE_invalid_bits (p : Layout) (κ : Nat)
    (w : Bits (witnessLength p)) (s : Bits κ) (μ : Bool) (y : Bits (witnessLength p))
    (h : rawR_KE p s w = false) :
    (C_KE p κ).eval (KE.joinInput w (KE.knownInput s μ y)) = (fun _ => false) := by
  rw [C_KE_eval, KE.totalKEFunction_join]
  simp [KE.evaluate, h, encodeOutput]

/-- Public cap for the actual single shared two-output NAND graph. -/
def gateCapacity (p : Layout) (κ : Nat) : Nat :=
  KERelationCircuit.relationCost p κ + 9 * witnessLength p + 13

theorem C_KE_gates_le (p : Layout) (κ : Nat) : (C_KE p κ).gates ≤ gateCapacity p κ :=
  selectorCircuit_gates_le _ (KERelationCircuit.relationCircuit_gates_le p κ)

/-- Fully explicit polynomial in dimensions, bit widths and statement capacity. -/
def gatePolynomial (rows coefficients fieldBits magnitudeBits capacity : Nat) : Nat :=
  KERelationCircuit.gatePolynomial rows coefficients fieldBits magnitudeBits capacity +
    9 * (coefficients * (magnitudeBits + 1) + 1) + 13

theorem gateCapacity_polynomial (p : Layout) (κ : Nat) :
    gateCapacity p κ = gatePolynomial p.rows p.coefficients (fieldWidth p)
      (SourceEncoding.magnitudeWidth p.radius) κ := by
  unfold gateCapacity gatePolynomial witnessLength
  rw [KERelationCircuit.relationCost_eq_polynomial]
  simp [KEWitnessEncoding.witnessLength, KEWitnessEncoding.payloadLength, SourceEncoding.bitLength]

theorem C_KE_polynomial_bound (p : Layout) (κ : Nat) :
    (C_KE p κ).gates ≤ gatePolynomial p.rows p.coefficients (fieldWidth p)
      (SourceEncoding.magnitudeWidth p.radius) κ := by
  rw [← gateCapacity_polynomial]
  exact C_KE_gates_le p κ

/-- A bounded graph value can be passed to the existing NAND garbling compiler. -/
def boundedC_KE (p : Layout) (κ : Nat) :
    {c : Circuit (inputs κ (witnessLength p)) 2 // c.gates ≤ gateCapacity p κ} :=
  ⟨C_KE p κ, C_KE_gates_le p κ⟩

theorem boundedC_KE_hgraph (p : Layout) (κ : Nat) :
    (fun x => parseOutput ((boundedC_KE p κ).val.eval x)) = KE.totalKEFunction (rawR_KE p) :=
  C_KE_hgraph p κ

end NuSeal.KESelectorCircuit

import Theoretical.Circuits.KERelationCircuitRows
import Theoretical.Circuits.KERelationCircuitChecks

/-! # The fixed-topology raw KE relation NAND circuit

The statement and witness are inputs. The only circuit parameters are public
lengths, dimensions, modulus and radius. Every canonicality, header, padding,
guard, modular matrix row, and exact integer norm check is explicit NAND syntax.
-/
namespace NuSeal.KERelationCircuit
open NandArithmetic KEStatementEncoding

/-- This graph is independent of all statement and witness bit contents. -/
def relationCircuit (p : Layout) (κ : Nat) : Circuit (inputs p κ) 1 :=
  ((validCircuit p κ).fanout
    (((witnessChecksCircuit p κ).fanout (rowsCircuit p κ)).comp Circuit.and)).comp Circuit.and

/-- Total equivalence, including every malformed statement and witness string. -/
theorem relationCircuit_eval_iff (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (relationCircuit p κ).eval (rawInputs p bits ω) 0 = true ↔ rawR_KE p bits ω = true := by
  rw [relationCircuit, Circuit.eval_andPair, Bool.and_eq_true, validCircuit_eval_iff,
    Circuit.eval_andPair, Bool.and_eq_true, witnessChecksCircuit_eval, rawR_KE_iff]
  by_cases hv : Valid p bits
  · have hq : 0 < p.q := hv.2.1.1
    rw [rowsCircuit_eval p hq bits ω]
    simp only [KEWitnessEncoding.ScalarRelation, candidate, rawCandidate]
    tauto
  · simp [hv]

theorem relationCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (relationCircuit p κ).eval (rawInputs p bits ω) 0 = rawR_KE p bits ω := by
  exact Bool.eq_iff_iff.mpr (relationCircuit_eval_iff p bits ω)

/-- One bound for every statement and witness contents at the public layout. -/
def relationCost (p : Layout) (κ : Nat) : Nat :=
  validCost p κ + witnessChecksCost p + rowsCost p + 4

theorem relationCircuit_gates_le (p : Layout) (κ : Nat) :
    (relationCircuit p κ).gates ≤ relationCost p κ := by
  simp only [relationCircuit, Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_and]
  have hv := validCircuit_gates_le p κ
  have hw := witnessChecksCircuit_gates_le p κ
  have hr := rowsCircuit_gates_le p κ
  unfold relationCost
  omega

/-- The single closed-form gate bound is a polynomial in public dimensions,
capacity, field-bit width and witness-magnitude width. No raw content occurs. -/
def gatePolynomial (rows coefficients fieldBits magnitudeBits capacity : Nat) : Nat :=
  5 * (40 * fieldBits + 6) +
  rows * (coefficients * (20 * fieldBits + 3) + 2) +
  rows * (20 * fieldBits + 3) + 3 * capacity + 6 +
  coefficients * (40 * magnitudeBits + 7) +
  coefficients * (21 * magnitudeBits * (2 * magnitudeBits + 1) + 3 +
    19 * (2 * magnitudeBits + 2 * coefficients + 2)) +
  20 * (2 * magnitudeBits + 2 * coefficients + 2) + 6 +
  rows * (4 * ((coefficients+1) *
    (21 * magnitudeBits * (fieldBits + magnitudeBits + 1) +
      2*(fieldBits+magnitudeBits)+3+19*(fieldBits+magnitudeBits+coefficients+2)) + 2 +
      (fieldBits+magnitudeBits+coefficients+2)*(48*(fieldBits+1)+2)) + 40*(fieldBits+1)+4) + 4

theorem relationCost_eq_polynomial (p : Layout) (κ : Nat) :
    relationCost p κ = gatePolynomial p.rows p.coefficients (fieldWidth p)
      (SourceEncoding.magnitudeWidth p.radius) κ := by
  unfold relationCost
  rw [witnessChecksCost_polynomial]
  unfold gatePolynomial validCost rowsCost rowCost rowModCost rowSumCost termCost productCost rowWidth
  ring

theorem relationCircuit_polynomial_bound (p : Layout) (κ : Nat) :
    (relationCircuit p κ).gates ≤ gatePolynomial p.rows p.coefficients (fieldWidth p)
      (SourceEncoding.magnitudeWidth p.radius) κ := by
  rw [← relationCost_eq_polynomial]
  exact relationCircuit_gates_le p κ

end NuSeal.KERelationCircuit

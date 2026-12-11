import Theoretical.Compiler.CompilerTagCircuit

set_option backward.isDefEq.respectTransparency false

/-!
# Ordinary Boolean-TM2 certificates for the original inverse tag permutation

The fixed public wire maps compile into finite NAND circuits. Every raw input
is a standard Boolean vector; constants are synthesized from an unrestricted
existing input wire. Literal, tape, complete finite-control, and transition
costs below are explicit polynomials in the public input, tag-count, and
tag-width parameters. The all-column output consists of `n` canonical `n`-bit
inverse-position words, in original-column-major order.

These are fixed-public-parameter certificates. They do not assert polynomial
runtime for a uniform compiler or a complete computational-security reduction.
-/
namespace NuSeal.CompilerTagCircuit
open NandArithmetic Turing Computability

/-- Monotone serialization bound for any finite NAND DAG with a gate budget.
The bound charges source framing, every unary gate address, and every output
address, even when a circuit uses fewer gates than its public budget. -/
theorem literalSize_le_of_gates_le {m k : Nat} (c : Circuit m k)
    (g : Nat) (hg : c.gates ≤ g) :
    NandTM2Framing.literalSize c ≤
      m + g * (2 * (m + g) + 3) + k * (m + g + 2) + 3 := by
  apply (NandTM2Framing.literalSize_le c).trans
  have ha : m + c.gates ≤ m + g := Nat.add_le_add_left hg m
  have hb : c.gates * (2 * (m + c.gates) + 3) ≤
      g * (2 * (m + g) + 3) :=
    Nat.mul_le_mul hg (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 3)
  have hc : k * (m + c.gates + 2) ≤ k * (m + g + 2) :=
    Nat.mul_le_mul_left k (Nat.add_le_add_right ha 2)
  omega

/-- Explicit literal budget for one original column's inverse-position word. -/
def literalBudget (m n w : Nat) : Nat :=
  m + gateBound n w * (2 * (m + gateBound n w) + 3) +
    n * (m + gateBound n w + 2) + 3

/-- Explicit literal budget for all inverse words, charging the complete
`n * n` copies of rank circuits used by the simple output bundle. -/
def allLiteralBudget (m n w : Nat) : Nat :=
  m + ((n * n) * gateBound n w) * (2 * (m + (n * n) * gateBound n w) + 3) +
    (n * n) * (m + (n * n) * gateBound n w + 2) + 3

/-- Serialized source header, gate stream, and output selectors for one rank. -/
theorem rankCircuit_literalSize_le {m n w : Nat} (seed : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) :
    NandTM2Framing.literalSize (rankCircuit seed tags i) ≤ literalBudget m n w := by
  exact literalSize_le_of_gates_le _ _ (rankCircuit_gates_le seed tags i)

/-- Serialized source header, gate stream, and all output selectors. -/
theorem ranksCircuit_literalSize_le {m n w : Nat} (seed : Fin n → Fin m)
    (tags : Fin n → Fin w → Fin m) :
    NandTM2Framing.literalSize (ranksCircuit seed tags) ≤ allLiteralBudget m n w := by
  exact literalSize_le_of_gates_le _ _ (ranksCircuit_gates_le seed tags)

/-- A direct call of the interpreter pays for the entire framed input tape. -/
theorem rankCircuit_encodedLength_le {m n w : Nat} (seed : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) (x : Fin m → Bool) :
    (NandTM2.encodeInput (rankCircuit seed tags i) x).length ≤
      m + literalBudget m n w := by
  rw [NandTM2.encodeInput_length]
  exact Nat.add_le_add_left (rankCircuit_literalSize_le seed tags i) m

/-- Framed interpreter tape bound for all original-column-major inverse words. -/
theorem ranksCircuit_encodedLength_le {m n w : Nat} (seed : Fin n → Fin m)
    (tags : Fin n → Fin w → Fin m) (x : Fin m → Bool) :
    (NandTM2.encodeInput (ranksCircuit seed tags) x).length ≤
      m + allLiteralBudget m n w := by
  rw [NandTM2.encodeInput_length]
  exact Nat.add_le_add_left (ranksCircuit_literalSize_le seed tags) m

/-- Complete finite control, including all finite callback truth tables. -/
theorem rankCircuit_controlSize_le {m n w : Nat} (seed : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) :
    (NandTM2Framing.controlDescription (NandTM2Framing.header m)
      (NandTM2Framing.suffix (rankCircuit seed tags i))).length ≤
        433 * (literalBudget m n w + 30) ^ 2 := by
  exact (NandTM2Framing.circuit_controlDescription_length_le
    (rankCircuit seed tags i)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right
        (rankCircuit_literalSize_le seed tags i) 30) 2))

/-- Complete finite control for the all-column inverse circuit. -/
theorem ranksCircuit_controlSize_le {m n w : Nat} (seed : Fin n → Fin m)
    (tags : Fin n → Fin w → Fin m) :
    (NandTM2Framing.controlDescription (NandTM2Framing.header m)
      (NandTM2Framing.suffix (ranksCircuit seed tags))).length ≤
        433 * (allLiteralBudget m n w + 30) ^ 2 := by
  exact (NandTM2Framing.circuit_controlDescription_length_le
    (ranksCircuit seed tags)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right
        (ranksCircuit_literalSize_le seed tags) 30) 2))

/-- Actual framing and interpreter transitions for one inverse word. -/
theorem rankCircuit_clock_le {m n w : Nat} (seed : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) :
    NandTM2Framing.totalClock (rankCircuit seed tags i) ≤
      24 * (m + literalBudget m n w) ^ 2 := by
  have h := NandTM2Framing.totalClock_le (rankCircuit seed tags i) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (rankCircuit_literalSize_le seed tags i) m) 2))

/-- Actual framing and interpreter transitions for all inverse words. -/
theorem ranksCircuit_clock_le {m n w : Nat} (seed : Fin n → Fin m)
    (tags : Fin n → Fin w → Fin m) :
    NandTM2Framing.totalClock (ranksCircuit seed tags) ≤
      24 * (m + allLiteralBudget m n w) ^ 2 := by
  have h := NandTM2Framing.totalClock_le (ranksCircuit seed tags) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (ranksCircuit_literalSize_le seed tags) m) 2))

/-- One actual Boolean TM2 consumes raw bits and produces the canonical inverse
position of the fixed original column. No seed-value hypothesis is required. -/
def inverseOutputsInTime {m n w : Nat} (seed : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) (x : Fin m → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (rankCircuit seed tags i))
      (List.ofFn x) (some (List.ofFn (inverseBits tags i x)))
        (24 * (m + literalBudget m n w) ^ 2) where
  steps := NandTM2Framing.totalClock (rankCircuit seed tags i)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, rankCircuit_eval seed tags i] using
      (NandTM2Framing.outputsInExactTime (rankCircuit seed tags i) x).evals_in_steps
  steps_le_m := rankCircuit_clock_le seed tags i

/-- One actual Boolean TM2 returns every inverse word in original-column-major
order; the input remains the ordinary, unframed Boolean vector. -/
def allInverseOutputsInTime {m n w : Nat} (seed : Fin n → Fin m)
    (tags : Fin n → Fin w → Fin m) (x : Fin m → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (ranksCircuit seed tags))
      (List.ofFn x) (some (List.ofFn (allInverseBits tags x)))
        (24 * (m + allLiteralBudget m n w) ^ 2) where
  steps := NandTM2Framing.totalClock (ranksCircuit seed tags)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, ranksCircuit_eval seed tags] using
      (NandTM2Framing.outputsInExactTime (ranksCircuit seed tags) x).evals_in_steps
  steps_le_m := ranksCircuit_clock_le seed tags

/-- Standard mathlib polytime certificate with literal costs openly charged in
the polynomial coefficient. Both encodings are the ordinary vector encoding. -/
noncomputable def inverseComputableInPolyTime {m n w : Nat} (seed : Fin m)
    (tags : Fin n → Fin w → Fin m) (i : Fin n) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding m).encode (NandTM2.vectorEncoding n).encode
      (inverseBits tags i : (Fin m → Bool) → (Fin n → Bool)) where
  tm := NandTM2Framing.circuitMachine (rankCircuit seed tags i)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 24 * (Polynomial.X + Polynomial.C (literalBudget m n w)) ^ 2
  outputsFun x := by
    change TM2OutputsInTime (NandTM2Framing.circuitMachine (rankCircuit seed tags i))
      (List.map id (List.ofFn x))
      (some (List.map id (List.ofFn (inverseBits tags i x)))) _
    simpa [NandTM2.vectorEncoding] using inverseOutputsInTime seed tags i x

/-- Standard mathlib polytime certificate for all inverse-position bits. The
entire bundled graph, framing, finite control, and output tape are charged. -/
noncomputable def allInverseComputableInPolyTime {m n w : Nat} (seed : Fin n → Fin m)
    (tags : Fin n → Fin w → Fin m) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding m).encode (NandTM2.vectorEncoding (n * n)).encode
      (allInverseBits tags : (Fin m → Bool) → (Fin (n * n) → Bool)) where
  tm := NandTM2Framing.circuitMachine (ranksCircuit seed tags)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 24 * (Polynomial.X + Polynomial.C (allLiteralBudget m n w)) ^ 2
  outputsFun x := by
    change TM2OutputsInTime (NandTM2Framing.circuitMachine (ranksCircuit seed tags))
      (List.map id (List.ofFn x))
      (some (List.map id (List.ofFn (allInverseBits tags x)))) _
    simpa [NandTM2.vectorEncoding] using allInverseOutputsInTime seed tags x

end NuSeal.CompilerTagCircuit

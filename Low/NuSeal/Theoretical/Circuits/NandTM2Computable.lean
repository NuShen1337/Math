import Theoretical.Circuits.NandTM2Execution

set_option backward.isDefEq.respectTransparency false

/-!
# Standard timed and polynomial-time certificates for the flat NAND evaluator

A fixed typed circuit specifies an input encoding that contains its actual
serialized program, together with the raw input bits. The underlying machine
and polynomial are uniform across all circuits. Program size is charged in the
actual input length. This proves evaluation, rather than polynomial-time
production of a circuit's syntax from some independent source language.
-/
namespace NuSeal.NandTM2
open NandMachine NandArithmetic Compiler Turing Computability

/-- Concrete upper bound for the real program-plus-input word. -/
theorem encodeInput_length_le {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    (encodeInput c x).length ≤ 2 * n + c.gates * (2 * (n + c.gates) + 3) +
      k * (n + c.gates + 2) + 3 := by
  have h := circuitBits_length_le c
  rw [encodeInput_length]
  omega

/-- Standard mathlib evidence with the exact executed number of transitions. -/
def outputsInExactTime {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    TM2OutputsInTime machine (encodeInput c x) (some (List.ofFn (c.eval x))) (totalClock c) where
  steps := totalClock c
  evals_in_steps := circuit_run c x
  steps_le_m := le_rfl

/-- Each input bit and each existing/new wire fits within the actual tape size. -/
theorem arity_wires_le_length {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    n + c.wires + 2 ≤ 2 * (encodeInput c x).length := by
  have h := sourceSize_le_encodedLength c
  have hw := c.program.wire_count
  rw [encodeInput_length]
  change c.wires = n + c.gates at hw
  omega

/-- Uniform quadratic in the actual serialized program-plus-input length. -/
theorem totalClock_le_encodedLength {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    totalClock c ≤ 18 * (encodeInput c x).length ^ 2 := by
  have ht := totalTime_le_encodedLength c
  have hp := arity_wires_le_length c x
  have hc : (circuitBits c).length ≤ (encodeInput c x).length := by
    rw [encodeInput_length]; omega
  have hsq : (circuitBits c).length ^ 2 ≤ (encodeInput c x).length ^ 2 :=
    Nat.pow_le_pow_left hc 2
  have hl : (encodeInput c x).length ≤ (encodeInput c x).length ^ 2 := by
    nlinarith [Nat.zero_le ((encodeInput c x).length - 1)]
  unfold totalClock
  nlinarith

/-- Mathlib's standard timed output predicate, including canonical cleanup. -/
def outputsInTime {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    TM2OutputsInTime machine (encodeInput c x) (some (List.ofFn (c.eval x)))
      (18 * (encodeInput c x).length ^ 2) where
  toEvalsTo := (outputsInExactTime c x).toEvalsTo
  steps_le_m := totalClock_le_encodedLength c x

/-- Ordinary fixed-width bit-vector decoder. -/
def vectorDecode (n : Nat) (bits : List Bool) : Option (Fin n → Bool) :=
  if bits.length = n then some (fun i => bits[i.val]?.getD false) else none

@[simp] theorem vectorDecode_ofFn {n : Nat} (x : Fin n → Bool) :
    vectorDecode n (List.ofFn x) = some x := by
  simp only [vectorDecode, List.length_ofFn, ↓reduceIte]
  congr 1
  funext i
  simp [i.isLt]

def vectorEncoding (n : Nat) : Encoding (Fin n → Bool) Bool where
  encode := List.ofFn
  decode := vectorDecode n
  decode_encode := vectorDecode_ofFn

/-- Extract the raw input section; the circuit is fixed by this encoding. -/
def extractInput (n : Nat) (word : List Bool) : List Bool := (word.drop (n + 1)).take n

@[simp] theorem extractInput_encodeInput {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    extractInput n (encodeInput c x) = List.ofFn x := by
  unfold extractInput encodeInput
  simp [List.append_assoc]

/-- Inputs encode the actual serialized circuit as well as the input bits.
The decoder need only be a left inverse; it does not claim to validate a file. -/
def inputEncoding {n k : Nat} (c : Circuit n k) : Encoding (Fin n → Bool) Bool where
  encode := encodeInput c
  decode := fun word => vectorDecode n (extractInput n word)
  decode_encode x := by rw [extractInput_encodeInput, vectorDecode_ofFn]

/-- One and the same six-stack Boolean machine evaluates every typed circuit.
Only the input encoding carries the chosen circuit, and its size is charged. -/
noncomputable def computableInPolyTime {n k : Nat} (c : Circuit n k) :
    TM2ComputableInPolyTime (inputEncoding c).encode (vectorEncoding k).encode c.eval where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 18 * Polynomial.X ^ 2
  outputsFun x := by
    change TM2OutputsInTime machine (List.map id (encodeInput c x))
      (some (List.map id (List.ofFn (c.eval x)))) _
    simpa [inputEncoding, id_eq] using outputsInTime c x

/-- A uniform constant upper bound on primitive operations in any transition. -/
def primitiveBound : Stmt → Nat
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => 1 + primitiveBound q
  | .branch _ q r => 1 + max (primitiveBound q) (primitiveBound r)
  | .goto _ | .halt => 1

theorem program_primitive_bound (l : Label) : primitiveBound (program l) ≤ 8 := by
  cases l <;> simp [primitiveBound, program, move, jump, bitJump, stop]

theorem stacks_card : @Fintype.card machine.K machine.kFin = 6 := by decide

theorem alphabets_card (k : machine.K) : Fintype.card (machine.Γ k) = 2 := by
  change Fintype.card Bool = 2
  decide

theorem register_card : @Fintype.card machine.σ machine.σFin = 3 := by decide

theorem labels_card : @Fintype.card machine.Λ machine.ΛFin = 26 := by decide

end NuSeal.NandTM2

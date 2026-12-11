import Theoretical.Circuits.NandTM2FramingExecution

set_option backward.isDefEq.respectTransparency false

/-!
# Ordinary-vector polynomial time with explicit fixed-graph cost

The input encoding is exactly `List.ofFn`; the circuit bytes live in bounded
compiled control and are physically written before interpretation. The same
numerical bound works across all circuits when their literal size is charged.
This does not construct a uniform circuit generator or a full QPT reduction.
Security uses of a family of these machines require an accepted nonuniform
security model and a polynomial circuit/advice-size envelope.
-/
namespace NuSeal.NandTM2Framing
open Turing Computability NandTM2 NandMachine NandArithmetic Compiler

/-- A uniform numerical bound in ordinary input length plus measured compiled literals. -/
theorem totalClock_le {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    totalClock c ≤ 24 * ((List.ofFn x).length + literalSize c) ^ 2 := by
  have ht := NandTM2.totalClock_le_encodedLength c x
  rw [NandTM2.encodeInput_length] at ht
  have hp := sourceSize_le_encodedLength c
  have hl : n + literalSize c ≤ (n + literalSize c) ^ 2 := by
    dsimp [literalSize] at *
    nlinarith
  simp only [List.length_ofFn]
  unfold totalClock framingClock
  change NandTM2.totalClock c ≤ 18 * (n + literalSize c) ^ 2 at ht
  have hpos : 1 ≤ n + literalSize c := by dsimp [literalSize]; omega
  nlinarith

def outputsInTime {n k : Nat} (c : Circuit n k) (x : Fin n → Bool) :
    TM2OutputsInTime (circuitMachine c) (List.ofFn x) (some (List.ofFn (c.eval x)))
      (24 * ((List.ofFn x).length + literalSize c) ^ 2) where
  toEvalsTo := (outputsInExactTime c x).toEvalsTo
  steps_le_m := totalClock_le c x

/-- A fixed circuit really accepts the standard vector encoding. Its measured
literal size appears explicitly as the polynomial's constant parameter. -/
noncomputable def computableInPolyTime {n k : Nat} (c : Circuit n k) :
    TM2ComputableInPolyTime (vectorEncoding n).encode (vectorEncoding k).encode c.eval where
  tm := circuitMachine c
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 24 * (Polynomial.X + Polynomial.C (literalSize c)) ^ 2
  outputsFun x := by
    change TM2OutputsInTime (circuitMachine c) (List.map id (List.ofFn x))
      (some (List.map id (List.ofFn (c.eval x)))) _
    simpa [vectorEncoding, id_eq] using outputsInTime c x

/-- Literal size has the existing explicit quadratic gate/address serialization bound. -/
theorem literalSize_le {n k : Nat} (c : Circuit n k) :
    literalSize c ≤ n + c.gates * (2 * (n + c.gates) + 3) +
      k * (n + c.gates + 2) + 3 := circuitBits_length_le c

end NuSeal.NandTM2Framing

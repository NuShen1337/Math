import Theoretical.Circuits.KERelationCircuitMod
import Theoretical.Circuits.KESelectorCircuit
import Theoretical.Probability.ModuloSamplerActual
import Theoretical.Circuits.NandTM2FramingResources

/-!
# Actual fixed-bit modulo sampling on a Boolean TM2

A fixed public modulus is compiled into a NAND long-division graph. The raw
input is exactly the original little-endian random tape, without pinned bits
or an encoded program. Three NAND gates manufacture constants from a genuine
input bit. Framing writes each compiled literal and moves each raw bit at its
proved per-bit cost before running the six-stack NAND interpreter.

The result is a standard mathlib timed/polytime certificate, with graph,
literal, and complete finite-control bounds. This is fixed-public-parameter
compilation: no uniform code-generator runtime or global QPT reduction is
asserted. In particular, `Nat.mod` occurs in the proved specification, not as
a unit-cost instruction or callback of the executing machine.
-/
set_option maxHeartbeats 4000000
namespace NuSeal.ModuloSamplerTM2
open NandArithmetic InnerMatrixScheme ModuloSampler Turing Computability

/-- Canonical, fixed-width output of the deterministic modulo sampler. -/
def moduloBits {n : Nat} (w q : Nat) (bits : Fin n → Bool) : Fin w → Bool :=
  KEStatementEncoding.encodeNat w (bitsNat bits % q)

/-- Synthesize constants, perform long division, and discard the unused high bit.
The seed is one existing input wire, and its value is completely unrestricted. -/
def moduloCircuit {n : Nat} (seed : Fin n) (w q : Nat) : Circuit n w :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants seed)).comp
    ((Circuit.modWord (KESelectorCircuit.one n)
      (Circuit.select (fun i : Fin n => i.castAdd 2)) w q).mapOutput Fin.castSucc)

/-- Exact gate count, including all constant generation and division stages. -/
def gateBudget (n w : Nat) : Nat := 4 + n * (48 * (w + 1) + 2)

@[simp] theorem moduloCircuit_gates {n : Nat} (seed : Fin n) (w q : Nat) :
    (moduloCircuit seed w q).gates = gateBudget n w := by
  simp [moduloCircuit, gateBudget]
  omega

/-- Arithmetic correctness on every raw tape; there is no pin hypothesis. -/
theorem moduloCircuit_value {n : Nat} (seed : Fin n) (w q : Nat)
    (hq : 0 < q) (hfit : q ≤ 2 ^ w) (bits : Fin n → Bool) :
    wordValue ((moduloCircuit seed w q).eval bits) = bitsNat bits % q := by
  have hp :
      Fin.append bits ((KESelectorCircuit.constants seed).eval bits) =
        KESelectorCircuit.pinned bits := by
    rw [KESelectorCircuit.constants_eval]
    rfl
  simp only [moduloCircuit, Circuit.eval_comp, Circuit.eval_fanout,
    Circuit.eval_select, Circuit.eval_mapOutput, Function.comp_def, id_eq]
  rw [hp]
  rw [wordValue_dropLast_mod,
    Circuit.modWord_value _ _ _ _ _ (KESelectorCircuit.pinned_one bits) hq hfit]
  have he : (Circuit.select (fun i : Fin n => i.castAdd 2)).eval
      (KESelectorCircuit.pinned bits) = bits := by
    funext i
    simp
  rw [he, ← bitsNat_eq_wordValue, Nat.mod_eq_of_lt
    (lt_of_lt_of_le (Nat.mod_lt _ hq) hfit)]

/-- All output bits agree with the canonical codec, not only their residue class. -/
theorem moduloCircuit_eval {n : Nat} (seed : Fin n) (w q : Nat)
    (hq : 0 < q) (hfit : q ≤ 2 ^ w) (bits : Fin n → Bool) :
    (moduloCircuit seed w q).eval bits = moduloBits w q bits := by
  rw [← KEStatementEncoding.encodeNat_decodeNat
    ((moduloCircuit seed w q).eval bits), KEStatementEncoding.decodeNat_eq_wordValue,
    moduloCircuit_value seed w q hq hfit]
  rfl

/-- Actual gate/address serialization, as an explicit polynomial in tape and output widths. -/
def literalBudget (n w : Nat) : Nat :=
  n + gateBudget n w * (2 * (n + gateBudget n w) + 3) +
    w * (n + gateBudget n w + 2) + 3

/-- Includes the real source header, operation stream, and output addresses. -/
theorem moduloCircuit_literalSize_le {n : Nat} (seed : Fin n) (w q : Nat) :
    NandTM2Framing.literalSize (moduloCircuit seed w q) ≤ literalBudget n w := by
  simpa only [moduloCircuit_gates, literalBudget] using
    NandTM2Framing.literalSize_le (moduloCircuit seed w q)

/-- If the uniform interpreter is used directly, its entire framed tape is charged. -/
theorem moduloCircuit_encodedLength_le {n : Nat} (seed : Fin n) (w q : Nat)
    (bits : Fin n → Bool) :
    (NandTM2.encodeInput (moduloCircuit seed w q) bits).length ≤
      n + literalBudget n w := by
  have h := moduloCircuit_literalSize_le seed w q
  rw [NandTM2.encodeInput_length]
  exact Nat.add_le_add_left h n

/-- Complete serialized control, including all finite callback truth tables. -/
theorem moduloCircuit_controlSize_le {n : Nat} (seed : Fin n) (w q : Nat) :
    (NandTM2Framing.controlDescription (NandTM2Framing.header n)
      (NandTM2Framing.suffix (moduloCircuit seed w q))).length ≤
        433 * (literalBudget n w + 30) ^ 2 := by
  exact (NandTM2Framing.circuit_controlDescription_length_le
    (moduloCircuit seed w q)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right
        (moduloCircuit_literalSize_le seed w q) 30) 2))

/-- Both framing and execution have their proved transition cost. -/
theorem moduloCircuit_clock_le {n : Nat} (seed : Fin n) (w q : Nat) :
    NandTM2Framing.totalClock (moduloCircuit seed w q) ≤
      24 * (n + literalBudget n w) ^ 2 := by
  have h := NandTM2Framing.totalClock_le (moduloCircuit seed w q) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (moduloCircuit_literalSize_le seed w q) n) 2))

/-- The machine consumes ordinary raw bits and halts with canonical modulo bits. -/
def moduloOutputsInTime {n : Nat} (seed : Fin n) (w q : Nat)
    (hq : 0 < q) (hfit : q ≤ 2 ^ w) (bits : Fin n → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (moduloCircuit seed w q))
      (List.ofFn bits) (some (List.ofFn (moduloBits w q bits)))
        (24 * (n + literalBudget n w) ^ 2) where
  steps := NandTM2Framing.totalClock (moduloCircuit seed w q)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, moduloCircuit_eval seed w q hq hfit] using
      (NandTM2Framing.outputsInExactTime (moduloCircuit seed w q) bits).evals_in_steps
  steps_le_m := moduloCircuit_clock_le seed w q

/-- A standard mathlib polynomial-time certificate on ordinary vector encodings.
The fixed-circuit literal budget appears openly in the polynomial coefficient. -/
noncomputable def moduloComputableInPolyTime {n : Nat} (seed : Fin n) (w q : Nat)
    (hq : 0 < q) (hfit : q ≤ 2 ^ w) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding n).encode (NandTM2.vectorEncoding w).encode
      (moduloBits w q : (Fin n → Bool) → (Fin w → Bool)) where
  tm := NandTM2Framing.circuitMachine (moduloCircuit seed w q)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 24 * (Polynomial.X + Polynomial.C (literalBudget n w)) ^ 2
  outputsFun bits := by
    change TM2OutputsInTime (NandTM2Framing.circuitMachine (moduloCircuit seed w q))
      (List.map id (List.ofFn bits))
      (some (List.map id (List.ofFn (moduloBits w q bits)))) _
    simpa [NandTM2.vectorEncoding] using moduloOutputsInTime seed w q hq hfit bits

end NuSeal.ModuloSamplerTM2

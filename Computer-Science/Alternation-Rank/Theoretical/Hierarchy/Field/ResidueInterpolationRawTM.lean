import Theoretical.Hierarchy.Field.ResidueInterpolationRawTMModel
import Theoretical.Hierarchy.Field.ResidueInterpolationTM
import Theoretical.Machines.Circuits.RawCircuitTM

namespace NPOracle.BinaryResidue

open Turing StateTransition

private theorem raw_word_length_le {n : Nat} (C : BooleanCircuit n) :
    (ActualRankEncoding.encodeCircuit C).length ≤
      n + 2 * C.gateCount + 2 + (5 + n + C.gateCount) * C.formulaNodes := by
  have hgate (i : Fin C.gateCount) : (ThresholdEncoding.encodeFormula (C.gate i)).length ≤
      (5 + n + C.gateCount) * (C.gate i).size := by
    refine (Nat.le_add_right _ 1).trans ((ThresholdEncoding.formula_lengths _).2.trans ?_)
    apply Nat.mul_le_mul_right
    have hi := i.isLt
    omega
  have hforest (ids : List (Fin C.gateCount)) : (ids.flatMap fun i => ThresholdEncoding.encodeFormula (C.gate i)).length ≤
      (5 + n + C.gateCount) * (ids.map fun i => (C.gate i).size).sum := by
    induction ids with
    | nil => simp
    | cons i ids ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add (hgate i) ih
  have h := hforest (List.finRange C.gateCount)
  have hout := C.output.isLt
  unfold ActualRankEncoding.encodeCircuit ActualRankEncoding.encodeFields BooleanCircuit.formulaNodes
  simp only [List.length_append, ThresholdEncoding.unary_length]
  omega

theorem interpolation_raw_word_bound {h D : Nat} (modulus : Coefficients h)
    (nodes samples : Fin (D + 1) → Coefficients h) (point : Coefficients h) (i : Fin h) :
    (RawCircuitTM.input (interpolationInput point samples)
      (ActualRankEncoding.encodeCircuit (interpolationBitCircuit modulus nodes i))).length ≤ interpolationRawWordBound h D := by
  let circuit := interpolationBitCircuit modulus nodes i
  have hg : circuit.gateCount = (D + 1) + (D + 1) := rfl
  have hn := interpolation_bit_circuit_nodes modulus nodes i
  have hr := raw_word_length_le circuit
  unfold interpolationRawWordBound RawCircuitTM.input
  simp only [List.length_append, ThresholdEncoding.unary_length, List.length_ofFn]
  rw [hg] at hr
  have hm := Nat.mul_le_mul_left (5 + (D + 2) * h + ((D + 1) + (D + 1))) hn
  dsimp only [circuit] at hr
  omega

/-- The same standard finite TM₂ handles the raw interpolation circuit:
it parses the serialized input and evaluates the encoded interpolation bit
within the stated clock. -/
theorem interpolation_bit_raw_tm_clock {h D : Nat} (modulus : Coefficients h)
    (nodes samples : Fin (D + 1) → Coefficients h) (point : Coefficients h) (i : Fin h) :
    Nonempty (TM2OutputsInTime RawCircuitTM.machine
      (RawCircuitTM.input (interpolationInput point samples)
        (ActualRankEncoding.encodeCircuit (interpolationBitCircuit modulus nodes i)))
      (some [coefficientBit (interpolateValue modulus nodes samples point i)])
      (interpolationRawClock h D)) := by
  obtain ⟨run⟩ := RawCircuitTM.raw_circuit_quadratic (interpolationBitCircuit modulus nodes i)
    (interpolationInput point samples)
  rw [interpolation_bit_circuit_eval] at run
  have hlength := interpolation_raw_word_bound modulus nodes samples point i
  refine ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩
  unfold interpolationRawClock
  gcongr

end NPOracle.BinaryResidue

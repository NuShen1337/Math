import Theoretical.Hierarchy.Advice.UnframedMajorityTM
import Theoretical.Hierarchy.Advice.StrictMajorityCompose

namespace NPOracle.UnframedMajorityTM

open Turing StateTransition ThresholdEncoding

private theorem count_both (bits : List Bool) : bits.count false + bits.count true = bits.length := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    cases bit <;> simp <;> omega

theorem output_on_even_stream (k : Nat) (bits : List Bool) (h : bits.length = 2 * k) :
    output bits = StrictMajorityTM.output (unary k ++ bits) := by
  have total := count_both bits
  rw [h] at total
  have compare : bits.count false < bits.count true ↔ k < bits.count true := by omega
  simp only [output, StrictMajorityTM.output, readUnary_encode]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using compare)

theorem output_on_toda_majority (k : Nat) (answers : Transcript (2 * k)) :
    output (List.ofFn answers) = [TodaExistential.majority answers] :=
  (output_on_even_stream k (List.ofFn answers) List.length_ofFn).trans (StrictMajorityTM.output_on_toda_majority k answers)

theorem tm_clock_for_toda_majority (k : Nat) (answers : Transcript (2 * k)) :
    Nonempty (TM2OutputsInTime machine (List.ofFn answers) (some [TodaExistential.majority answers]) (4 * k + 2)) := by
  have run := unframed_majority_clock (List.ofFn answers)
  rw [output_on_toda_majority] at run
  have hclock : clock.eval (List.ofFn answers).length = 4 * k + 2 := by
    simp only [clock, List.length_ofFn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  rwa [hclock] at run

noncomputable def polynomialMachine : TM2ComputableInPolyTime id id output where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := clock
  outputsFun input := by
    change TM2OutputsInTime machine (input.map id) (some ((output input).map id)) (clock.eval input.length)
    have conversion := congrArg₂ (fun src dst : List Bool => TM2OutputsInTime machine src (some dst) (clock.eval input.length))
      (List.map_id input) (List.map_id (output input))
    exact conversion.symm ▸ Classical.choice (unframed_majority_clock input)

/-- The preceding machine need only generate its Boolean response stream.
No threshold field is required to compose it with the majority machine. -/
noncomputable def polynomialPostprocessor {f : List Bool → List Bool} (front : TM2ComputableInPolyTime id id f) :
    TM2ComputableInPolyTime id id (fun input => output (f input)) :=
  BitMachineCompose.polynomialComposition front polynomialMachine

theorem postprocessor_on_toda_majority {f : List Bool → List Bool} (front : TM2ComputableInPolyTime id id f)
    (input : List Bool) (k : Nat) (answers : Transcript (2 * k)) (shape : f input = List.ofFn answers) :
    let executable := polynomialPostprocessor front
    Nonempty (TM2OutputsInTime executable.tm (input.map executable.inputAlphabet.symm)
      (some ([TodaExistential.majority answers].map executable.outputAlphabet.symm)) (executable.time.eval input.length)) := by
  let executable := polynomialPostprocessor front
  have run := executable.outputsFun input
  change EvalsToInTime executable.tm.step (initList executable.tm (input.map executable.inputAlphabet.symm))
    (some (haltList executable.tm ((output (f input)).map executable.outputAlphabet.symm))) (executable.time.eval input.length) at run
  rw [shape, output_on_toda_majority] at run
  exact ⟨run⟩

end NPOracle.UnframedMajorityTM

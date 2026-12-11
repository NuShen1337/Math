import Theoretical.Hierarchy.Advice.StrictMajorityTM
import Theoretical.Machines.BitOracle.BitMachineCompose
import Theoretical.Hierarchy.Toda.TodaQuantifierStepModel

namespace NPOracle.StrictMajorityTM

open Turing StateTransition ThresholdEncoding

theorem count_true_sum (bits : List Bool) : bits.count true = (bits.map fun b => if b then 1 else 0).sum := by
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> simp [ih, Nat.add_comm]

theorem output_on_toda_majority (k : Nat) (answers : Transcript (2 * k)) :
    output (unary k ++ List.ofFn answers) = [TodaExistential.majority answers] := by
  rw [output, readUnary_encode, TodaExistential.majority]
  have h : (List.ofFn answers).count true = ∑ i, if answers i then 1 else 0 := by
    rw [count_true_sum, List.map_ofFn, List.sum_ofFn]
    rfl
  change [decide (k < (List.ofFn answers).count true)] = _
  rw [h]

theorem tm_clock_for_toda_majority (k : Nat) (answers : Transcript (2 * k)) :
    Nonempty (TM2OutputsInTime machine (unary k ++ List.ofFn answers) (some [TodaExistential.majority answers]) (6 * k + 4)) := by
  have run := majority_machine_clock (unary k ++ List.ofFn answers)
  rw [output_on_toda_majority] at run
  have hclock : clock.eval (unary k ++ List.ofFn answers).length = 6 * k + 4 := by
    simp only [clock, List.length_append, List.length_ofFn, unary_length, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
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
    exact conversion.symm ▸ Classical.choice (majority_machine_clock input)

/-- Any certified polynomial-time raw-bit producer of a threshold and its
answer tape composes with the actual majority machine. The bridge copies
the full intermediate word and charges its length. -/
noncomputable def polynomialPostprocessor {f : List Bool → List Bool} (front : TM2ComputableInPolyTime id id f) :
    TM2ComputableInPolyTime id id (fun input => output (f input)) :=
  BitMachineCompose.polynomialComposition front polynomialMachine

theorem postprocessor_on_toda_majority {f : List Bool → List Bool} (front : TM2ComputableInPolyTime id id f)
    (input : List Bool) (k : Nat) (answers : Transcript (2 * k)) (shape : f input = unary k ++ List.ofFn answers) :
    let executable := polynomialPostprocessor front
    Nonempty (TM2OutputsInTime executable.tm (input.map executable.inputAlphabet.symm)
      (some ([TodaExistential.majority answers].map executable.outputAlphabet.symm)) (executable.time.eval input.length)) := by
  let executable := polynomialPostprocessor front
  have run := executable.outputsFun input
  change EvalsToInTime executable.tm.step (initList executable.tm (input.map executable.inputAlphabet.symm))
    (some (haltList executable.tm ((output (f input)).map executable.outputAlphabet.symm))) (executable.time.eval input.length) at run
  rw [shape, output_on_toda_majority] at run
  exact ⟨run⟩

end NPOracle.StrictMajorityTM

import Theoretical.Witness.LayerThresholdInputTMModel
import Theoretical.Machines.Core.ClockedTM2Machine
import Theoretical.Machines.Core.ThresholdEncoding

namespace NPOracle.OracleDiagonal.LayerThresholdInputTM

open Turing ThresholdEncoding
open ClockedTM2Budget.Machine (UniformRun)

abbrev Segment := UniformRun (fun _ : Bool => machine.step)

local macro "input_step" : tactic =>
  `(tactic| simp [FinTM2.step, machine, TM2.step, TM2.stepAux, cfg, tapes, instructions, read, jump,
    finish, pushMarks, pushDigit, List.replicate_succ] <;>
    first | (funext k; cases k <;> rfl) | (apply congrArg some; congr 1; funext k; cases k <;> rfl))

private theorem tag_bit (raw : List Bool) (t : Tapes) :
    machine.step (cfg (some .tag) true {t with raw := true :: raw}) =
      some (cfg (some .tag) true
        {t with raw := raw, width := t.width + 1, marks := t.marks + 4, revAddress := true :: t.revAddress}) := by
  input_step

private theorem tag_end (raw : List Bool) (t : Tapes) :
    machine.step (cfg (some .tag) true {t with raw := false :: raw}) =
      some (cfg (some .reverse) true {t with raw := raw, revAddress := false :: t.revAddress}) := by input_step

private theorem tag_missing (t : Tapes) :
    machine.step (cfg (some .tag) true {t with raw := []}) =
      some (cfg none true {t with raw := []} (some false)) := by input_step

/-- The unary field creates both a width tape and the exact number of
positions for the guessed witness. -/
theorem run_tag (q : Nat) (raw : List Bool) (t : Tapes) :
    Segment (cfg (some .tag) true {t with raw := unary q ++ raw}) (q + 1)
      (cfg (some .reverse) true
        {t with raw := raw, width := t.width + q, marks := t.marks + 4 * q, revAddress := false :: (List.replicate q true ++ t.revAddress)}) := by
  induction q generalizing t with
  | zero => exact .step (fun _ => tag_end raw t) (.refl _)
  | succ n ih =>
    let next := {t with raw := unary n ++ raw, width := t.width + 1, marks := t.marks + 4, revAddress := true :: t.revAddress}
    have run := UniformRun.step (fun _ => tag_bit (unary n ++ raw) t) (ih next)
    have markSize : t.marks + 4 + 4 * n = t.marks + 4 * (n + 1) := by omega
    have widthSize : t.width + 1 + n = t.width + (n + 1) := by omega
    have order : List.replicate n true ++ true :: t.revAddress = List.replicate (n + 1) true ++ t.revAddress := by
      rw [List.replicate_add, List.append_assoc]
      rfl
    change Segment (cfg (some .tag) true {t with raw := true :: (unary n ++ raw)}) _ _ at run
    simpa only [next, widthSize, markSize, order, unary, List.replicate_succ, List.cons_append] using run

/-- A tag without its terminating zero is rejected in the same scan. -/
theorem run_missing (q : Nat) (t : Tapes) :
    Segment (cfg (some .tag) true {t with raw := List.replicate q true}) (q + 1)
      (cfg none true
        {t with raw := [], width := t.width + q, marks := t.marks + 4 * q, revAddress := List.replicate q true ++ t.revAddress} (some false)) := by
  induction q generalizing t with
  | zero => exact .step (fun _ => tag_missing t) (.refl _)
  | succ n ih =>
    let next := {t with raw := List.replicate n true, width := t.width + 1, marks := t.marks + 4, revAddress := true :: t.revAddress}
    have run := UniformRun.step (fun _ => tag_bit (List.replicate n true) t) (ih next)
    have markSize : t.marks + 4 + 4 * n = t.marks + 4 * (n + 1) := by omega
    have widthSize : t.width + 1 + n = t.width + (n + 1) := by omega
    have order : List.replicate n true ++ true :: t.revAddress = List.replicate (n + 1) true ++ t.revAddress := by
      rw [List.replicate_add, List.append_assoc]
      rfl
    dsimp only [next] at run
    rw [widthSize, markSize, order] at run
    exact run

private theorem reverse_bit (b : Bool) (raw : List Bool) (t : Tapes) :
    machine.step (cfg (some .reverse) true {t with raw := b :: raw}) =
      some (cfg (some .reverse) true {t with raw := raw, little := b :: t.little}) := by input_step

private theorem reverse_end (t : Tapes) :
    machine.step (cfg (some .reverse) true {t with raw := []}) =
      some (cfg (some .subtract) true {t with raw := []}) := by input_step

theorem run_reverse (raw : List Bool) (t : Tapes) :
    Segment (cfg (some .reverse) true {t with raw := raw}) (raw.length + 1)
      (cfg (some .subtract) true {t with raw := [], little := raw.reverse ++ t.little}) := by
  induction raw generalizing t with
  | nil => exact .step (fun _ => reverse_end t) (.refl _)
  | cons b raw ih =>
    let next := { t with raw := raw, little := b :: t.little }
    have run := UniformRun.step (fun _ => reverse_bit b raw t) (ih next)
    have order : raw.reverse ++ b :: t.little = (b :: raw).reverse ++ t.little := by simp [List.reverse_cons, List.append_assoc]
    dsimp only [next] at run
    rw [order] at run
    exact run

end NPOracle.OracleDiagonal.LayerThresholdInputTM

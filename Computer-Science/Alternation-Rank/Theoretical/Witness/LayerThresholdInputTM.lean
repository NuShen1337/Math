import Theoretical.Witness.LayerThresholdInputLoad
import Theoretical.Witness.LayerThresholdBits

namespace NPOracle.OracleDiagonal.LayerThresholdInputTM

open Turing BinaryWord
open ClockedTM2Budget.Machine (UniformRun)

local macro "input_step" : tactic =>
  `(tactic| simp [FinTM2.step, machine, TM2.step, TM2.stepAux, cfg, tapes, instructions, read, jump,
    finish, pushDigit, List.replicate_succ, Function.update] <;>
    first | (funext k; cases k <;> rfl) | (apply congrArg some; congr 1; funext k; cases k <;> rfl))

private theorem subtract_bit (width : Nat) (borrow : Bool) (little : List Bool) (t : Tapes) :
    machine.step (cfg (some .subtract) borrow {t with width := width + 1, little := little}) =
      some (cfg (some .subtract) (borrow && !little.headD false)
        {t with width := width, little := little.tail, digits := (little.headD false != borrow) :: t.digits}) := by
  cases little <;> input_step

private theorem subtract_end (borrow : Bool) (t : Tapes) :
    machine.step (cfg (some .subtract) borrow {t with width := 0}) =
      some (cfg (some .check) borrow {t with width := 0}) := by input_step

theorem run_subtract (width : Nat) (borrow : Bool) (little : List Bool) (t : Tapes) :
    let r := LayerThresholdBits.subtract width borrow little
    Segment (cfg (some .subtract) borrow {t with width := width, little := little}) (width + 1)
      (cfg (some .check) r.borrow {t with width := 0, little := r.high, digits := r.digits.reverse ++ t.digits}) := by
  induction width generalizing borrow little t with
  | zero => exact .step (fun _ => subtract_end borrow {t with little := little}) (.refl _)
  | succ n ih =>
    let digit := little.headD false != borrow
    let next := {t with width := n, little := little.tail, digits := digit :: t.digits}
    let reduced := LayerThresholdBits.subtract n (borrow && !little.headD false) little.tail
    have run := UniformRun.step (fun _ => subtract_bit n borrow little t)
      (ih (borrow && !little.headD false) little.tail next)
    have order : reduced.digits.reverse ++ digit :: t.digits = (digit :: reduced.digits).reverse ++ t.digits := by
      simp [List.reverse_cons, List.append_assoc]
    change Segment _ _ (cfg (some .check) reduced.borrow
      {t with width := 0, little := reduced.high, digits := reduced.digits.reverse ++ digit :: t.digits}) at run
    rw [order] at run
    exact run

private theorem check_zero_cell (borrow : Bool) (little : List Bool) (t : Tapes) :
    machine.step (cfg (some .check) borrow {t with little := false :: little}) =
      some (cfg (some .check) borrow {t with little := little}) := by input_step

private theorem check_overflow (borrow : Bool) (little : List Bool) (t : Tapes) :
    machine.step (cfg (some .check) borrow {t with little := true :: little}) =
      some (cfg none true {t with little := little} (some false)) := by input_step

private theorem check_end (borrow : Bool) (t : Tapes) :
    machine.step (cfg (some .check) borrow {t with little := []}) =
      some (if borrow then cfg none true {t with little := []} (some true) else cfg (some .build) false {t with little := []}) := by
  cases borrow <;> input_step

theorem run_high_zero (borrow : Bool) (little : List Bool) (t : Tapes) (zero : littleValue little = 0) :
    Segment (cfg (some .check) borrow {t with little := little}) (little.length + 1)
      (if borrow then cfg none true {t with little := []} (some true) else cfg (some .build) false {t with little := []}) := by
  induction little generalizing t with
  | nil => exact .step (fun _ => check_end borrow t) (.refl _)
  | cons b little ih =>
    cases b
    · have tail : littleValue little = 0 := by simp [littleValue] at zero; omega
      exact .step (fun _ => check_zero_cell borrow little t) (ih t tail)
    · simp [littleValue] at zero

theorem run_high_nonzero (borrow : Bool) (little : List Bool) (t : Tapes) (nz : littleValue little ≠ 0) :
    ∃ spent ≤ little.length + 1, ∃ c, Segment (cfg (some .check) borrow {t with little := little}) spent c ∧
      c.l = none ∧ c.var.result = some false := by
  induction little generalizing t with
  | nil => exact False.elim (nz rfl)
  | cons b little ih =>
    cases b
    · have tail : littleValue little ≠ 0 := by intro h; exact nz (by simp [littleValue, h])
      obtain ⟨spent, time, c, run, stop, value⟩ := ih t tail
      exact ⟨spent + 1, by simp only [List.length_cons]; omega, c,
        .step (fun _ => check_zero_cell borrow little t) run, stop, value⟩
    · exact ⟨1, by omega, _, .step (fun _ => check_overflow borrow little t) (.refl _), rfl, rfl⟩

private theorem build_bit (b : Bool) (digits : List Bool) (t : Tapes) :
    machine.step (cfg (some .build) false {t with digits := b :: digits}) =
      some (cfg (some .build) false {t with digits := digits, revAddress := b :: t.revAddress}) := by input_step

private theorem build_end (t : Tapes) :
    machine.step (cfg (some .build) false {t with digits := []}) =
      some (cfg (some .ready) false {t with digits := []}) := by input_step

theorem run_build (digits : List Bool) (t : Tapes) :
    Segment (cfg (some .build) false {t with digits := digits}) (digits.length + 1)
      (cfg (some .ready) false {t with digits := [], revAddress := digits.reverse ++ t.revAddress}) := by
  induction digits generalizing t with
  | nil => exact .step (fun _ => build_end t) (.refl _)
  | cons b ds ih =>
    let next := {t with digits := ds, revAddress := b :: t.revAddress}
    have run := UniformRun.step (fun _ => build_bit b ds t) (ih next)
    have order : ds.reverse ++ b :: t.revAddress = (b :: ds).reverse ++ t.revAddress := by simp [List.reverse_cons, List.append_assoc]
    dsimp only [next] at run
    rw [order] at run
    exact run

end NPOracle.OracleDiagonal.LayerThresholdInputTM

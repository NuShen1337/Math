import Theoretical.Machines.Core.FixedFramedPartTM
import Theoretical.Rank.TimedMachineRank
import Theoretical.Machines.BitOracle.BitMachineClean
import Theoretical.Machines.BitOracle.BitOracleTrace

namespace NPOracle.FixedFramedPartTM

open Turing StateTransition BitOracleTime Polynomial

variable {front : Bool} {w : Nat}

private def controlRank : Option (Label w) → Nat
  | none => 0
  | some .header => 5
  | some .body => 6
  | some (.suffix _) => 4
  | some .tail => 3
  | some .restore => 2

private def rank (c : Cfg w) : Nat :=
  8 * (c.stk .input).length + 3 * (c.stk .length).length + (c.stk .reversed).length + controlRank c.l

local macro "part_rank" : tactic =>
  `(tactic| simp [rank, controlRank, instructions, TM2.stepAux, pop, push, jump, reject, keep, Function.update, *] <;> omega)

private theorem rank_decreases {a b : Cfg w} (run : (machine front w).step a = some b) : rank b < rank a := by
  obtain ⟨l, reg, tape⟩ := a
  cases l with
  | none => cases run
  | some l =>
    change some (TM2.stepAux (instructions front w l) reg tape) = some b at run
    obtain rfl := Option.some.inj run
    cases l with
    | header =>
      cases h : tape .input with
      | nil => part_rank
      | cons bit _ => cases bit <;> cases front <;> part_rank
    | body =>
      cases h : tape .length with
      | nil => part_rank
      | cons _ _ => cases source : tape .input <;> cases front <;> part_rank
    | suffix i =>
      by_cases positive : 0 < i.val
      · cases h : tape .input <;> cases front <;> part_rank
      · cases front <;> part_rank
    | tail => cases h : tape .input <;> part_rank
    | restore => cases h : tape .reversed <;> part_rank

private theorem next_exists (front : Bool) (a : Cfg w) (ready : a.l ≠ none) :
    ∃ b, (machine front w).step a = some b := by
  obtain ⟨l, r, t⟩ := a
  cases l with
  | none => exact False.elim (ready rfl)
  | some l => exact ⟨TM2.stepAux (instructions front w l) r t, rfl⟩

theorem part_total_clock (front : Bool) (w : Nat) (bits : List Bool) :
    ∃ b : Cfg w, Runs front (initList (machine front w) bits) b (8 * bits.length + 5) ∧ b.l = none := by
  have rankInitial : rank (initList (machine front w) bits) = 8 * bits.length + 5 := by
    rw [input_config]
    rfl
  exact rankInitial ▸ timed_run_of_rank (machine front w).step rank (fun c => c.l = none)
    (next_exists front) (fun _ _ h => rank_decreases h) (initList (machine front w) bits)

noncomputable def selected (front : Bool) (width : Nat) (bits : List Bool) : List Bool :=
  (Classical.choose (part_total_clock front width bits)).stk .output

theorem selected_part (front : Bool) (word tape tail : List Bool) :
    selected front tape.length (ThresholdEncoding.unary word.length ++ word ++ tape ++ tail) =
      if front then ThresholdEncoding.unary word.length ++ word ++ tape else tail := by
  let bits := ThresholdEncoding.unary word.length ++ word ++ tape ++ tail
  obtain ⟨target, run, stop, output⟩ := part_run front word tape tail
  let terminal := Classical.choose (part_total_clock front tape.length bits)
  have actual := Classical.choose_spec (part_total_clock front tape.length bits)
  obtain ⟨_, _, a⟩ := TraceWithin.of_ordinary_run actual.1
  obtain ⟨_, _, b⟩ := TraceWithin.of_ordinary_run run
  have halted {c : Cfg tape.length} (l : c.l = none) : (machine front tape.length).step c = none := by
    obtain ⟨label, reg, tapes⟩ := c
    change label = none at l
    subst label
    rfl
  have same : terminal = target := (a.unique_at_halt (halted actual.2) b (halted stop)).1
  exact (congrArg (fun (c : Cfg tape.length) => c.stk .output) same).trans output

private noncomputable def totalClock : Polynomial Nat := C 8 * X + C 5

noncomputable def generator (front : Bool) (w : Nat) : SATQueryCertificate.Generator where
  machine := BitMachineClean.machine (machine front w) (BitMachineClean.workSlots (machine front w))
  inputBool := rfl
  outputBool := rfl
  generate := selected front w
  clock := BitMachineClean.clock (machine front w) totalClock
  runs bits := by
    let a := machine front w
    let target := Classical.choose (part_total_clock front w bits)
    have actual := Classical.choose_spec (part_total_clock front w bits)
    have standard := BitMachineClean.clean_clock a bits target _ actual.1 actual.2
    have time : (BitMachineClean.clock a totalClock).eval bits.length =
        (8 * bits.length + 5) + (BitMachineClean.workSlots a).length *
          (bits.length + (8 * bits.length + 5) * StackRunSize.machineBound a + 1) + 3 := by
      simp [BitMachineClean.clock, totalClock]
    exact time.symm ▸ standard

end NPOracle.FixedFramedPartTM

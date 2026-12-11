import Theoretical.Machines.SAT.SATFrameMergeTM
import Theoretical.Machines.BitOracle.BitMachineClean
import Theoretical.Machines.BitOracle.BitOracleTrace

namespace NPOracle.SATFrameMergeTM

open Turing StateTransition BitOracleTime Polynomial

private def controlRank : Option Label → Nat
  | none => 0
  | some .frame => 7
  | some .header => 6
  | some .word => 9
  | some .length => 8
  | some .payload => 10
  | some .restore => 2
  | some .count => 1

private def rank (c : Cfg) : Nat :=
  12 * (c.stk .input).length + 4 * (c.stk .remaining).length + 3 * (c.stk .length).length +
    2 * (c.stk .reversed).length + (c.stk .count).length + controlRank c.l

local macro "merge_rank" : tactic =>
  `(tactic| simp [rank, controlRank, instructions, TM2.stepAux, pop, pushBit, jump, clearHalt, Function.update, *] <;> omega)

private theorem rank_decreases {a b : Cfg} (run : machine.step a = some b) : rank b < rank a := by
  obtain ⟨l, reg, tape⟩ := a
  cases l with
  | none => cases run
  | some l =>
    change some (TM2.stepAux (instructions l) reg tape) = some b at run
    obtain rfl := Option.some.inj run
    cases l with
    | frame => cases h : tape .input <;> merge_rank
    | header =>
      cases h : tape .input with
      | nil => merge_rank
      | cons bit _ => cases bit <;> merge_rank
    | word => cases h : tape .remaining <;> merge_rank
    | length =>
      cases h : tape .input with
      | nil => merge_rank
      | cons bit _ => cases bit <;> merge_rank
    | payload =>
      cases h : tape .length with
      | nil => merge_rank
      | cons _ _ => cases source : tape .input <;> merge_rank
    | restore => cases h : tape .reversed <;> merge_rank
    | count => cases h : tape .count <;> merge_rank

private theorem finite_run (a : Cfg) : ∃ b, Runs a b (rank a) ∧ b.l = none := by
  cases location : a.l with
  | none => exact ⟨a, ⟨⟨⟨0, rfl⟩, Nat.zero_le _⟩⟩, location⟩
  | some l =>
    let b := TM2.stepAux (instructions l) a.var a.stk
    have progress : machine.step a = some b := by
      obtain ⟨label, reg, tape⟩ := a
      change label = some l at location
      subst label
      rfl
    have decreases := rank_decreases progress
    obtain ⟨c, run, halted⟩ := finite_run b
    obtain ⟨run⟩ := run
    have one : EvalsToInTime machine.step a (some b) 1 := ⟨⟨1, progress⟩, le_rfl⟩
    have all := EvalsToInTime.trans machine.step 1 (rank b) a b (some c) one run
    exact ⟨c, ⟨⟨all.toEvalsTo, all.steps_le_m.trans (by omega)⟩⟩, halted⟩
termination_by rank a

theorem merge_total_clock (bits : List Bool) :
    ∃ b : Cfg, Runs (initList machine bits) b (12 * bits.length + 7) ∧ b.l = none := by
  have rankInitial : rank (initList machine bits) = 12 * bits.length + 7 := by
    have initial : initList machine bits = config (some .frame) {input := bits} := by
      refine congrArg (TM2.Cfg.mk (some Label.frame) (none : Option Bool)) ?_
      funext k; cases k <;> rfl
    rw [initial]
    rfl
  exact rankInitial ▸ finite_run (initList machine bits)

noncomputable def merged (bits : List Bool) : List Bool :=
  (Classical.choose (merge_total_clock bits)).stk .output

theorem merged_frames (batches : List (List (List Bool))) :
    merged (input batches) = RawSATBatch.frameWords batches.flatten := by
  let data := input batches
  let terminal := Classical.choose (merge_total_clock data)
  let expected := haltList machine (RawSATBatch.frameWords batches.flatten)
  have actual := Classical.choose_spec (merge_total_clock data)
  obtain ⟨_, _, trace⟩ := TraceWithin.of_ordinary_run actual.1
  have standard := merge_frames_clock batches
  obtain ⟨_, _, expectedTrace⟩ := TraceWithin.of_ordinary_run standard
  have halted {c : Cfg} (endAt : c.l = none) : machine.step c = none := by
    obtain ⟨l, r, t⟩ := c
    change l = none at endAt
    subst l
    rfl
  have same : terminal = expected := (trace.unique_at_halt (halted actual.2) expectedTrace (halted rfl)).1
  exact (congrArg (fun (c : Cfg) => c.stk .output) same).trans
    (BitMachineCompose.halt_at machine (RawSATBatch.frameWords batches.flatten))

private noncomputable def totalClock : Polynomial Nat := C 12 * X + C 7

noncomputable def mergeGenerator : SATQueryCertificate.Generator where
  machine := BitMachineClean.machine machine (BitMachineClean.workSlots machine)
  inputBool := rfl
  outputBool := rfl
  generate := merged
  clock := BitMachineClean.clock machine totalClock
  runs bits := by
    let target := Classical.choose (merge_total_clock bits)
    have actual := Classical.choose_spec (merge_total_clock bits)
    have standard := BitMachineClean.clean_clock machine bits target _ actual.1 actual.2
    have time : (BitMachineClean.clock machine totalClock).eval bits.length =
        (12 * bits.length + 7) + (BitMachineClean.workSlots machine).length *
          (bits.length + (12 * bits.length + 7) * StackRunSize.machineBound machine + 1) + 3 := by
      simp [BitMachineClean.clock, totalClock]
    exact time.symm ▸ standard

end NPOracle.SATFrameMergeTM

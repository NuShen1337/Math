import Theoretical.Rank.GlobalRankExpandTM
import Theoretical.Rank.RankSearchValue

namespace NPOracle.GlobalRankEncoding

open Turing StateTransition

private theorem searchTime_mono {n m : Nat} (h : n ≤ m) :
    RankSearchTM.timeBound n ≤ RankSearchTM.timeBound m := by
  unfold RankSearchTM.timeBound
  gcongr

/-- The global threshold encoding first expands in quadratic time. The
raw actual-rank search then recovers the same exact rank, with its clock
bounded in the original input length. -/
theorem exactValueByExpansion (input : List Bool) :
    let answer (word : List Bool) := @decide (ActualRankEncoding.Language word) (Classical.propDecidable _)
    ∃ expanded c,
      Nonempty (EvalsToInTime GlobalRankExpandTM.machine.step (initList GlobalRankExpandTM.machine input)
        (some expanded) (GlobalRankExpandTM.timeBound input.length)) ∧
      GlobalRankExpandTM.machine.step expanded = none ∧
      GlobalRankExpandTM.result expanded = expand input ∧
      Nonempty (EvalsToInTime (RankSearchTM.step answer)
        (initList RankSearchTM.machine (GlobalRankExpandTM.result expanded))
        (some c) (RankSearchTM.timeBound (5 * input.length))) ∧
      RankSearchTM.step answer c = none ∧
      (c.stk (.search .output)).length = ((readInstance input).map Instance.queries).getD 0 ∧
      match readInstance input with
      | none => ThresholdEncoding.readNat (c.stk (.search .output)) = 0
      | some I =>
        IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries)
          (ThresholdEncoding.readNat (c.stk (.search .output))) := by
  dsimp only
  let answer (word : List Bool) := @decide (ActualRankEncoding.Language word) (Classical.propDecidable _)
  obtain ⟨expanded, hr, hs, out, _⟩ := GlobalRankExpandTM.run_expand input
  obtain ⟨c, ⟨run⟩, halt, width, value⟩ := ActualRankEncoding.exactValueMachine (expand input)
  have hw := searchTime_mono (expand_length input)
  refine ⟨expanded, c, hr, hs, out, ?_, halt, ?_, ?_⟩
  · rw [out]
    exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hw⟩⟩
  · rw [width, expand_read]
    cases readInstance input <;> rfl
  · cases h : readInstance input with
    | none =>
      have ha := (expand_read input).trans (congrArg (Option.map toActual) h)
      rw [value]
      simp [ActualRankEncoding.exactValueProgram, ha, OracleDecision.eval]
    | some I =>
      have ha : ActualRankEncoding.readInstance (expand input) = some (toActual I) := by
        rw [expand_read, h]
        rfl
      have respects : Respects (toActual I).signs.graph (toActual I).system := by
        rw [system_top]
        exact fun _ _ _ _ _ => trivial
      have hrank := (ActualRankEncoding.exactValueProgram_spec ha).1 respects
      rw [system_top] at hrank
      rw [value]
      exact hrank

end NPOracle.GlobalRankEncoding

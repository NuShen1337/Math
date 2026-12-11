import Theoretical.Rank.RankThresholdSearch
import Theoretical.Rank.RankBisectionTM

namespace NPOracle

open StateTransition

private theorem prepared_search_clock {header input : List Bool} {width : Nat}
    (head : header.length ≤ input.length) (queries : width ≤ input.length) :
    RankBisectionTM.timeBound header [] width ≤ 12 * (input.length + 1) * (2 * input.length + 2) := by
  unfold RankBisectionTM.timeBound
  apply Nat.mul_le_mul (Nat.mul_le_mul_left 12 (by omega))
  simp only [List.length_nil]
  omega

namespace GlobalRankEncoding

/-- After decoding, a fixed oracle TM2 solves the structural-rank search
with quadratic time in the original bit length and exactly q output bits. -/
theorem thresholdMachine_exact {input : List Bool} {I : Instance} (h : readInstance input = some I) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    ∃ c, Nonempty (EvalsToInTime (RankBisectionTM.step answer) (RankBisectionTM.start (thresholdWord I 0) I.queries)
      (some c) (12 * (input.length + 1) * (2 * input.length + 2))) ∧
      RankBisectionTM.step answer c = none ∧ (c.stk .output).length = I.queries ∧
      IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) (ThresholdEncoding.readNat (c.stk .output)) := by
  dsimp only
  let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
  let header := thresholdWord I 0
  have hanswer (bits : List Bool) : answer (header ++ bits) =
      (answer ∘ thresholdWord I) (ThresholdEncoding.readNat bits) := by
    unfold answer Language Function.comp
    apply decide_eq_decide.mpr
    rw [show readInstance (header ++ bits) = _ from read_thresholdHeader I bits,
      show readInstance (thresholdWord I (ThresholdEncoding.readNat bits)) = _ from readInstance_encode _]
  obtain ⟨⟨run, time⟩, halt, hout⟩ := RankBisectionTM.run_bisection answer header I.queries
  have value := RankBisectionTM.searchBits_eval answer (answer ∘ thresholdWord I) header I.queries hanswer
  have adapt : exactValueProgram input =
      (OracleDiagonal.rankSearch 0 I.queries).mapAddress (thresholdWord I) := by
    simp [exactValueProgram, h]
  have intended := (exactValueProgram_spec h).1
  rw [adapt, OracleDecision.eval_mapAddress, ← value] at intended
  have hl := (exactValueProgram_spec h).2.2.2.1
  exact ⟨_, ⟨⟨run, time.trans (prepared_search_clock (thresholdHeader_length h) hl)⟩⟩, halt,
    by simp only [hout, RankBisectionTM.searchBits_length, List.length_nil, Nat.zero_add], hout.symm ▸ intended⟩

end GlobalRankEncoding

namespace ActualRankEncoding

/-- The same machine works for actual rank with an actual threshold oracle.
It returns zero when the decoded sign tables are invalid. -/
theorem thresholdMachine_exact {input : List Bool} {I : Instance} (h : readInstance input = some I) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    ∃ c, Nonempty (EvalsToInTime (RankBisectionTM.step answer) (RankBisectionTM.start (thresholdWord I 0) I.queries)
      (some c) (12 * (input.length + 1) * (2 * input.length + 2))) ∧
      RankBisectionTM.step answer c = none ∧ (c.stk .output).length = I.queries ∧
      (Respects I.signs.graph I.system →
        IsRank I.signs.graph I.outputCircuit.eval I.system (ThresholdEncoding.readNat (c.stk .output))) ∧
      (¬ Respects I.signs.graph I.system → ThresholdEncoding.readNat (c.stk .output) = 0) := by
  dsimp only
  let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
  let header := thresholdWord I 0
  have hanswer (bits : List Bool) : answer (header ++ bits) =
      (answer ∘ thresholdWord I) (ThresholdEncoding.readNat bits) := by
    unfold answer Language Function.comp
    apply decide_eq_decide.mpr
    rw [show readInstance (header ++ bits) = _ from read_thresholdHeader I bits,
      show readInstance (thresholdWord I (ThresholdEncoding.readNat bits)) = _ from readInstance_encode _]
  obtain ⟨⟨run, time⟩, halt, hout⟩ := RankBisectionTM.run_bisection answer header I.queries
  have value := RankBisectionTM.searchBits_eval answer (answer ∘ thresholdWord I) header I.queries hanswer
  have adapt : exactValueProgram input =
      (OracleDiagonal.rankSearch 0 I.queries).mapAddress (thresholdWord I) := by
    simp [exactValueProgram, h]
  obtain ⟨good, bad, _, _, hl, _⟩ := exactValueProgram_spec h
  rw [adapt, OracleDecision.eval_mapAddress, ← value] at good bad
  exact ⟨_, ⟨⟨run, time.trans (prepared_search_clock (thresholdHeader_length h) hl)⟩⟩, halt,
    by simp only [hout, RankBisectionTM.searchBits_length, List.length_nil, Nat.zero_add],
    hout.symm ▸ good, hout.symm ▸ bad⟩

end ActualRankEncoding

end NPOracle

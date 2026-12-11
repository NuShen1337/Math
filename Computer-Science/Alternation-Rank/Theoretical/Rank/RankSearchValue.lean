import Theoretical.Rank.RankSearchTM
import Theoretical.Rank.RankRawThresholdHeader

namespace NPOracle.ActualRankEncoding

open Turing StateTransition

/-- Exact rank on the raw input tape. The machine halts on every bit word.
A rejected encoding has empty output, interpreted as zero. -/
theorem exactValueMachine (input : List Bool) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    ∃ c, Nonempty (EvalsToInTime (RankSearchTM.step answer) (initList RankSearchTM.machine input)
        (some c) (RankSearchTM.timeBound input.length)) ∧
      RankSearchTM.step answer c = none ∧
      (c.stk (.search .output)).length = ((readInstance input).map Instance.queries).getD 0 ∧
      ThresholdEncoding.readNat (c.stk (.search .output)) = (exactValueProgram input).eval answer := by
  dsimp only
  let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
  cases h : readInstance input with
  | none =>
    obtain ⟨c, run, stop, out⟩ := RankSearchTM.run_rejected answer h
    refine ⟨c, run, stop, ?_, ?_⟩
    · simp [out]
    · rw [out]
      simp only [exactValueProgram, h]
      rfl
  | some I =>
    obtain ⟨signs, suffix, hraw, hsplit, _, hread⟩ := rawThresholdLayout h
    let header := ThresholdEncoding.unary I.queries ++ signs ++
      (encodeFields (fun i => encodeCircuit (I.localCircuit i)) ++ encodeCircuit I.outputCircuit)
    have hquery (bits : List Bool) : answer (header ++ bits) =
        (answer ∘ thresholdWord I) (ThresholdEncoding.readNat bits) := by
      unfold answer Language Function.comp
      exact decide_eq_decide.mpr (by
        rw [show readInstance (header ++ bits) = _ from hread bits,
          show readInstance (thresholdWord I _) = _ from readInstance_encode _])
    have hwidth := (exactValueProgram_spec h).2.2.2.2.1
    obtain ⟨c, run, stop, out⟩ := RankSearchTM.run_decoded answer I input header signs suffix hraw hsplit hwidth
    refine ⟨c, run, stop, ?_, ?_⟩
    · simp [out, RankBisectionTM.searchBits_length]
    · rw [out, RankBisectionTM.searchBits_eval answer (answer ∘ thresholdWord I) header I.queries hquery]
      simp only [exactValueProgram, h, OracleDecision.eval_mapAddress]
      rfl

end NPOracle.ActualRankEncoding

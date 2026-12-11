import Theoretical.Witness.ClassicalLayerBisectionModel
import Theoretical.Machines.Core.ClockedLayerThreshold
import Theoretical.Rank.RankBisectionTM

namespace NPOracle.OracleDiagonal.ClassicalLayerBisection

open StateTransition

/-- Binary search with the explicit mark verifier computes the target on
every oracle, in a quadratic clock after the unary width has been loaded. -/
theorem run (q : Nat) (O : Oracle) :
    ∃ bits : Word, bits.length = q ∧
      Nonempty (EvalsToInTime (RankBisectionTM.step (answer q O))
        (RankBisectionTM.start [] q) (some (RankBisectionTM.final [] bits)) (clock q)) ∧
      RankBisectionTM.step (answer q O) (RankBisectionTM.final [] bits) = none ∧
      ((ThresholdEncoding.readNat bits % 2) == 1) = orderedLayerLabel q O := by
  let bits := RankBisectionTM.searchBits (answer q O) [] [] q
  obtain ⟨exec, halted, _⟩ := RankBisectionTM.run_bisection (answer q O) [] q
  have size : bits.length = q := by
    simpa only [List.length_nil, Nat.zero_add] using RankBisectionTM.searchBits_length (answer q O) [] [] q
  have value := RankBisectionTM.searchBits_eval (answer q O) (fun cut => layerThreshold q cut O) [] q
    (fun bits => by simp [answer, ClockedLayerThreshold.query_answer])
  refine ⟨bits, size, exec, halted, ?_⟩
  change (ThresholdEncoding.readNat bits % 2 == 1) =
    ((rankSearch 0 q).eval (fun cut => layerThreshold q cut O) % 2 == 1)
  rw [show ThresholdEncoding.readNat bits = _ from value]

theorem calls (q : Nat) (O : Oracle) :
    ((rankSearch 0 q).trace (fun cut => (ClockedLayerThreshold.query q cut).answer O)).length = q ∧
      ∀ cut ∈ (rankSearch 0 q).trace (fun cut => (ClockedLayerThreshold.query q cut).answer O),
        0 < cut ∧ cut < 2 ^ q ∧ (ClockedLayerThreshold.query q cut).budget = 4 * q + 1 ∧
          (ClockedLayerThreshold.query q cut).clock = 6 * q + 1 := by
  have count := rankSearch_trace 0 q (fun cut => (ClockedLayerThreshold.query q cut).answer O)
  refine ⟨count.1, fun cut member => ?_⟩
  have range := count.2 cut member
  exact ⟨range.1, by simpa using range.2, rfl, rfl⟩

end NPOracle.OracleDiagonal.ClassicalLayerBisection

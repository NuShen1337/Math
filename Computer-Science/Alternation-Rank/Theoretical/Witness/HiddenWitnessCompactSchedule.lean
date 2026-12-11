import Theoretical.Witness.HiddenWitnessOptimum
import Theoretical.Quantum.ZeroQuerySchedule

namespace NPOracle.OrderedWitness

open QuantumQuery OrderedGramSDP

/-- Zero-width direct stages may be omitted when comparing the underlying
NP width schedule with the optimal abstract ordered-parity query plan. -/
theorem hidden_optimum_compare_compact {a marks r tests directBudget : Nat}
    {width : Nat → Nat} (hmarks : 0 < marks) (htests : 1 ≤ tests) :
    ∃ abstractBest : ℝ,
      (∀ q, LinearBitAchieves a (widthFromList (positiveWidths width r))
        (positiveWidths width r).length q ↔ q ≤ abstractBest) ∧
      abstractBest ≤ hiddenOptimum a marks width r tests directBudget ∧
      hiddenOptimum a marks width r tests directBudget ≤
        min 1 (abstractBest + hiddenReplacementLoss marks width r tests directBudget) := by
  obtain ⟨best, hbest, hlower, hupper⟩ := hidden_optimum_compare (a := a) (width := width)
    (r := r) (directBudget := directBudget) hmarks htests
  exact ⟨best, fun q => linear_bit_achieves_compress_empty.symm.trans (hbest q), hlower, hupper⟩

end NPOracle.OrderedWitness

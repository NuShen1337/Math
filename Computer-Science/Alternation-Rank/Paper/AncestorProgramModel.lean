import Paper.TreeModel
import Theoretical.Rank.RankProgramModel

namespace NPOracle.RankTruncation

open SignedTree

namespace Program

variable (D : Program) (J : Transcript D.q)

noncomputable def ancestorMask : Transcript D.q := fun i =>
  @decide (∃ k, J k = true ∧ Reaches D.graph i k) (Classical.propDecidable _)

/-- Guarding the target suffices since every parent of a retained vertex is retained. -/
noncomputable abbrev project : Program where
  q := D.q
  size := D.size
  graph := {
    pos := fun i j => D.ancestorMask J i = true ∧ D.graph.pos i j
    neg := fun i j => D.ancestorMask J i = true ∧ D.graph.neg i j }
  output := D.output
  verify := fun i p y => D.ancestorMask J i && D.verify i p y

end Program

end NPOracle.RankTruncation

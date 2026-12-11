import Theoretical.Hierarchy.H2.H2ClosureModel
import Theoretical.Rank.RankClassModel
import Theoretical.Machines.Core.HistoryCompilerModel
import Theoretical.Machines.Core.HistoryReplayModel
import Theoretical.Machines.BitOracle.BitOracleFiniteModel

namespace NPOracle.H2RankLower

open Polynomial BitOracleTime BitOracleReplay RawSATBatch RankTruncation

/-- Overflow predicate on a random tape `t` for an adaptive step machine `M`
equipped with signed dependency graphs `G` and rank budget `budget` (`§11.5`). -/
def stepOverflow (M : Machine) {c p : Polynomial Nat} (G : Graphs c p)
    (O : List Bool → Prop) (budget : Polynomial Nat) (w : List Bool)
    (t : Transcript (c.eval w.length)) : Prop :=
  RankAtLeast (G w t) (fun v => report M (replay M (beforeInput w t) (List.ofFn v)))
    (guarded M O (beforeInput w t) (p.eval w.length)) (budget.eval w.length + 1)

/-- Global (top-system) rank overflow predicate on a random tape `t` for `M`
and `G` (`§11.5`). -/
def stepGlobalOverflow (M : Machine) {c p : Polynomial Nat} (G : Graphs c p)
    (budget : Polynomial Nat) (w : List Bool) (t : Transcript (c.eval w.length)) : Prop :=
  RankAtLeast (G w t) (fun v => report M (replay M (beforeInput w t) (List.ofFn v)))
    (topSystem (p.eval w.length)) (budget.eval w.length + 1)

end NPOracle.H2RankLower

import Theoretical.Rank.RankBatchModel
import Theoretical.Machines.Core.WordBatchModel
import Theoretical.Hierarchy.Toda.TodaBatchModel

namespace NPOracle.ScoreMachine

open RankTruncation BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks

variable {c : Polynomial Nat}

abbrev Output (c m : Polynomial Nat) (D : Family c.eval) :=
  ∀ (w : List Bool) (t : Transcript (c.eval w.length)),
    Transcript (D w t).q → Transcript (m.eval w.length)

def OutputClock {m : Polynomial Nat} {D : Family c.eval} (g : Output c m D) : Prop :=
  ∀ {X : Type} {s : X → List Bool} (u : X → Sample c.eval)
    (v : ∀ x, Transcript (D (u x).1 (u x).2).q),
    Writes s (fun x => seed c.eval (u x)) → Writes s (fun x => List.ofFn (v x)) →
      Writes s (fun x => List.ofFn (g (u x).1 (u x).2 (v x)))

def size (p m : Polynomial Nat) (i : Nat) := (p.eval i+1)*(m.eval i+1)

end NPOracle.ScoreMachine

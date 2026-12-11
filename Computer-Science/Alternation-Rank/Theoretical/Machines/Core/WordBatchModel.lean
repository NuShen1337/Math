import Theoretical.Machines.BitOracle.BitBatchSubstitutionModel

namespace NPOracle.RawSATBatch

open BitOracleTime BitQuerySubstitution

/-- The same clock and list of queries work for every oracle. The
output stack can contain a whole binary integer. -/
def WordBatch (c : Polynomial Nat) (k : Nat → Nat)
    (ask : (w : List Bool) → Transcript (c.eval w.length) → Fin (k w.length) → List Bool)
    (post : (w : List Bool) → Transcript (c.eval w.length) → Transcript (k w.length) → List Bool) :=
  ∃ (M : Machine) (time : Polynomial Nat), ∀ O w t,
    TracedReturns M O (beforeInput w t) (post w t (fun i => O (ask w t i)))
      (time.eval w.length) (List.ofFn (ask w t))

end NPOracle.RawSATBatch

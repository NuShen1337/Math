import Theoretical.Quantum.CoherentModel
import Statement

namespace NPOracle

/-- An ordered threshold cut and its active phase eigenstate bit. -/
abbrev ThresholdPhase (a : Nat) := Fin (a + 2) × Bool

def thresholdPhase {a : Nat} (cut : ThresholdPhase a) (i : Fin (a + 1)) : Bool :=
  cut.2 && decide (cut.1.val ≤ i.val)

def batchPhaseWord {a : Nat} (cuts : List (ThresholdPhase a)) (i : Fin (a + 1)) : Bool :=
  cuts.foldr (fun cut acc => Bool.xor (thresholdPhase cut i) acc) false

/-- A phase query acts diagonally on the joint query and work registers. -/
def phaseState {B : Type} (phase : B → Bool) (x : EuclideanSpace ℂ B) :
    EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun b => if phase b then -(x b) else x b

end NPOracle

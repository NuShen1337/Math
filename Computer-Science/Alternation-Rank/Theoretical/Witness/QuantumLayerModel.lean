import Theoretical.Witness.WitnessScheduleModel
import Theoretical.Witness.OracleDiagonalModel

open scoped BigOperators

namespace NPOracle

namespace WitnessSchedule

variable {B : Type} [Fintype B] {a marks : Nat}

/-- Replaced direct stages have the same answers at every rank, once the
marks have been fixed. -/
def DirectStages (schedule : WitnessSchedule B a marks) (direct : Nat → Bool) : Prop :=
  ∀ t, direct t = true → ∀ (z : Witnesses a marks) (i : Fin (a + 1)) u,
    ((schedule.batch t).question u).monotoneAnswer (· ≤ ·) OrderedWitness.active i z =
      ((schedule.batch t).question u).monotoneAnswer (· ≤ ·) OrderedWitness.active 0 z

def paidWidth (schedule : WitnessSchedule B a marks) (direct : Nat → Bool) (t : Nat) : Nat :=
  if direct t then 0 else (schedule.batch t).width

noncomputable def orderedSuccess (schedule : WitnessSchedule B a marks) (r : Nat)
    (out : B → Bool) (i : Fin (a + 1)) (z : Witnesses a marks) : ℝ :=
  eventProbability (fun b => out b = parityLabel i)
    (runPrefix (schedule.original (OrderedWitness.active i)) (fun _ => schedule.initial) r z)

noncomputable def replacementLoss (schedule : WitnessSchedule B a marks) (r : Nat) : ℝ :=
  ∑ t ∈ Finset.range r, 2 * Real.sqrt ((schedule.batch t).width * ((schedule.batch t).budget : ℝ) / marks)

end WitnessSchedule

end NPOracle

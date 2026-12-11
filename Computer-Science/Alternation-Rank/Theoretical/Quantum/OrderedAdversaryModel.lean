import Theoretical.Quantum.OrderedPhaseModel
import Mathlib.Data.Nat.Log

open scoped BigOperators

namespace NPOracle

namespace OrderedAdversary

noncomputable def kernel (i j : Nat) : ℝ :=
  if i % 2 = j % 2 then 0 else 1 / ((max i j - min i j : Nat) : ℝ)

noncomputable def initialWeight (a : Nat) : ℝ :=
  (∑ i : Fin (a + 1), ∑ j : Fin (a + 1), kernel i.val j.val) / (a + 1)

noncomputable def oddReciprocal (d : Nat) : ℝ :=
  if d % 2 = 1 then 1 / (d : ℝ) else 0

noncomputable def progressOf {B : Type} [Fintype B] {a : Nat}
    (state : Fin (a + 1) → EuclideanSpace ℂ B) : ℝ :=
  (∑ i : Fin (a + 1), ∑ j : Fin (a + 1),
    kernel i.val j.val * (inner ℂ (state i) (state j)).re) / (a + 1)

structure PhasePlan (B : Type) [Fintype B] (a : Nat) (width : Nat → Nat) where
  initial : EuclideanSpace ℂ B
  unit_initial : ‖initial‖ = 1
  cuts : Nat → B → List (ThresholdPhase a)
  bounded : ∀ t b, (cuts t b).length ≤ width t
  post : Nat → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B)

namespace PhasePlan

variable {B : Type} [Fintype B] {a : Nat} {width : Nat → Nat}

def state (P : PhasePlan B a width) (t : Nat) (i : Fin (a + 1)) : EuclideanSpace ℂ B :=
  runPrefix (fun k i x => P.post k (phaseState (fun b => batchPhaseWord (P.cuts k b) i) x))
    (fun _ => P.initial) t i

noncomputable def progress (P : PhasePlan B a width) (t : Nat) : ℝ :=
  progressOf (P.state t)

end PhasePlan

end OrderedAdversary

end NPOracle

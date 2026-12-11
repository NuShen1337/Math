import Theoretical.Quantum.OrderedPhaseModel
import Mathlib.Data.Fintype.Pi

open scoped BigOperators

namespace NPOracle

namespace PhaseGram

def LegalWord (a m : Nat) :=
  {w : Fin (a + 1) → Bool //
    ∃ cuts : List (ThresholdPhase a), cuts.length ≤ m ∧ batchPhaseWord cuts = w}

noncomputable instance (a m : Nat) : Fintype (LegalWord a m) := by
  unfold LegalWord
  exact Fintype.ofFinite _

def sign (b : Bool) : ℝ := if b then -1 else 1

def wordProduct {a : Nat} (w : Fin (a + 1) → Bool) (i j : Fin (a + 1)) : ℝ :=
  sign (w i) * sign (w j)

/-- The threshold word indexed by a subset of the proper cuts. -/
def subsetWord {a : Nat} (cuts : Finset (Fin a)) (i : Fin (a + 1)) : Bool :=
  decide ((cuts.filter fun t => t.val + 1 ≤ i.val).card % 2 = 1)

noncomputable def convexGram {a m : Nat} (weight : LegalWord a m → ℝ)
    (i j : Fin (a + 1)) : ℂ :=
  ↑(∑ w, weight w * wordProduct w.val i j)

def PureBatchGram {a : Nat} (m : Nat) (G : Fin (a + 1) → Fin (a + 1) → ℂ) : Prop :=
  ∃ (B : Type) (finite : Fintype B),
    letI := finite
    ∃ (cuts : B → List (ThresholdPhase a)) (ψ : EuclideanSpace ℂ B),
      (∀ b, (cuts b).length ≤ m) ∧ ‖ψ‖ = 1 ∧
    ∀ i j, inner ℂ
      (phaseState (fun b => batchPhaseWord (cuts b) i) ψ)
      (phaseState (fun b => batchPhaseWord (cuts b) j) ψ) = G i j

end PhaseGram

end NPOracle

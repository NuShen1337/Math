import Statement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

namespace NPOracle.ProjectionBucket

variable {n k m : Nat} {W : Type}

/-- Witnesses certify membership and are never part of a counted string. -/
noncomputable def projected (R : Transcript n → W → Prop) : Finset (Transcript n) := by
  classical
  exact Finset.univ.filter fun x => ∃ w, R x w

def blocks (k n : Nat) : Transcript (k * n) ≃ (Fin k → Transcript n) :=
  (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)).symm.trans
    (Equiv.curry (Fin k) (Fin n) Bool)

def power (S : Finset (Transcript n)) (k : Nat) : Finset (Transcript (k * n)) :=
  (Fintype.piFinset fun _ : Fin k => S).map (blocks k n).symm.toEmbedding

end NPOracle.ProjectionBucket

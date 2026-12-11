import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators

namespace NPOracle

variable {B C Addr Work : Type} {k : Nat}

/-- Relabeling a computational basis, with arbitrary complex amplitudes. -/
def basisRelabel (p : B ≃ C) (x : EuclideanSpace ℂ B) : EuclideanSpace ℂ C :=
  WithLp.toLp 2 fun c => x (p.symm c)

abbrev basisPermutation (p : Equiv.Perm B) := basisRelabel p

abbrev BatchBasis (Addr Work : Type) (k : Nat) :=
  (Fin k → Addr) × (Fin k → Bool) × Work

def batchFlip (f : Addr → Bool) : BatchBasis Addr Work k → BatchBasis Addr Work k :=
  fun b => (b.1, (fun i => Bool.xor (b.2.1 i) (f (b.1 i))), b.2.2)

theorem batchFlip_involutive (f : Addr → Bool) :
    Function.Involutive (batchFlip (Work := Work) (k := k) f) := by
  rintro ⟨a, x, c⟩
  change (a, (fun i => Bool.xor (Bool.xor (x i) (f (a i))) (f (a i))), c) = (a, x, c)
  congr
  funext i
  cases x i <;> cases f (a i) <;> rfl

def batchPermutation (f : Addr → Bool) : Equiv.Perm (BatchBasis Addr Work k) :=
  (batchFlip_involutive f).toPerm (batchFlip f)

def batchMismatch (f g : Addr → Bool) (b : BatchBasis Addr Work k) : Prop :=
  ∃ i, f (b.1 i) ≠ g (b.1 i)

def runPrefix {Ω E : Type} (step : Nat → Ω → E → E) (start : Ω → E) : Nat → Ω → E
  | 0, z => start z
  | k + 1, z => step k z (runPrefix step start k z)

/-- The probability of a set of computational-basis outcomes. -/
noncomputable def eventProbability [Fintype B] (event : B → Prop) (x : EuclideanSpace ℂ B) : ℝ :=
  ∑ b, @ite ℝ (event b) (Classical.propDecidable _) (‖x b‖ ^ 2) 0

end NPOracle

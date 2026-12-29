import Statement.Foundations.Saturation.ArenaStrategy

/-! # The answer rows and the distinguished rank-one-score block -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

def answers (L : Table (Node m n) d) : Strategy m n d :=
  fun x a => L (some (x,a))

def flat (M : Strategy m n d) : Table (Fin m × Fin n) d :=
  fun u => M u.1 u.2

def anchored (K : Table (Fin m × Fin n) d) : Table (Node m n) d
  | none => 1
  | some u => K u

/-- This directed relation may include a loop. A loop forces its projection
to vanish during repair. No loop survives in the compiled simple graph. -/
def Arena.forbidden (G : Arena m n) (u v : Fin m × Fin n) : Prop :=
  G.rejects u.1 v.1 u.2 v.2

def volume (m n : ℕ) : ℝ := (m:ℝ)*n + 1

end BoundaryDomains.Saturation

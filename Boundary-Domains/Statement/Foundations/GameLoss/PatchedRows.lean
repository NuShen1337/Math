import Statement.Foundations.Saturation.AnswerTable
import Statement.Bounds.Geometry.Definitions

/-! # Incomplete measurements, completion and unused dimensions -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader Bounds

structure Patched (L : Table (Node m n) d) (N : Strategy m n d) (z : ℝ) : Prop where
  row : ∀ x, Clique (N x)
  ranks : ∀ x a, (N x a).rank = (answers L x a).rank
  error : ∀ x a, energy (N x a-answers L x a) ≤ 8*n*z^2*(N x a).rank

def residual (P : Table (Fin n) d) : Square d := 1-∑ a, P a

def vacancy (P : Table (Fin n) d) : ℝ := (residual P).rank

def missing (L : Table (Node m n) d) : ℝ := ((m+1:ℕ):ℝ)*d - totalRank L

structure Filled (N M K : Strategy m n d) : Prop where
  output : Measurement M
  add : ∀ x a, M x a = N x a + K x a
  proj : ∀ x a, IsProjection (K x a)
  total : ∀ x, ∑ a, K x a = residual (N x)

end BoundaryDomains.Saturation

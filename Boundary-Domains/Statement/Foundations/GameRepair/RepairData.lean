import Statement.Foundations.Experiments.JoinData

/-! # Successive restrictions of a finite list of projections -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

structure Controlled (s : Finset I) (M : Table I d) (z : ℝ) : Prop where
  proj : ∀ i ∈ s, IsProjection (M i)
  edge : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖M i * M j‖ ≤ z

/-- Q projects onto the image of P in the complement of B. The lift bounds
the cost of testing the next edge. -/
structure ImageOf (B P Q : Square d) (z : ℝ) : Prop where
  proj : IsProjection Q
  ranks : Q.rank = P.rank
  orth : B*Q = 0
  action : Q*P = (1-B)*P
  defect : ‖B*P‖ ≤ z
  lift : ∃ X : Square d, P*X = X ∧ (1-B)*X = Q ∧ (1-z^2)*‖X‖^2 ≤ 1

/-- Sums of the corrected projectors live in the span of the initial answers.
The error is the square of the one-sided subspace distance. -/
structure Recovery (s : Finset I) (M N : Table I d) (ε : ℝ) : Prop where
  proj : ∀ i ∈ s, IsProjection (N i)
  orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → N i * N j = 0
  ranks : ∀ i ∈ s, (N i).rank = (M i).rank
  error : ∀ i ∈ s, ‖(1-N i)*M i‖^2 ≤ ε
  span : ∀ A : Square d, (∀ i ∈ s, A*M i = 0) → ∀ i ∈ s, A*N i = 0

end BoundaryDomains.Saturation

import Statement.Inverse.ImaginaryTrace.SignBudget
import Statement.Inverse.ImaginaryTrace.MomentList

/-! # The coefficient and occurrence bounds for a joint test -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ : Type} {d : ℕ}

def componentWeight (N : κ → Bool → ℕ) (t : κ → Bool → ℚ) (ε : ℚ)
    (h : κ → Expr ι) (k : κ) (b : Bool) : ℝ :=
  (weight (component (h k) b) + ‖(t k b:ℂ)‖ + (ε:ℝ)) *
    (2 * (1 + 6 * (occurrences (fun _ => 1) (jointTests N t ε h (.inl (k,b))):ℝ)))

end BoundaryDomains.Moment

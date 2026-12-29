import Statement.Foundations.Reader.ReaderData

/-! # An exact clique before imposing the full rank condition -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}
variable {Z : Answer → Block ℂ d m}

structure Clique {I : Type*} (T : Table I d) : Prop where
  proj : ∀ i, IsProjection (T i)
  orth : ∀ i j, i ≠ j → T i * T j = 0

end BoundaryDomains.Reader

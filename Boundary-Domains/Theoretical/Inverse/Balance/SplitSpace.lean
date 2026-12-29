import Theoretical.Inverse.FieldBalance.AssignRanks

/-! # Distributing a complex projection among orthogonal summands -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem allocate_ranks (f : I → ℕ) (s : Finset I) {P : Square d}
    (hp : IsProjection P) (h : ∑ i ∈ s, f i ≤ P.rank) :
    ∃ T : Table I d, Clique T ∧ (∀ i, P*T i = T i) ∧ ∀ i ∈ s, (T i).rank = f i := by
  obtain ⟨T,ht,_,he,hr⟩ := allocate_field_ranks (F := .complex) f s hp (fun _ _ => trivial) h
  exact ⟨T,ht,he,hr⟩

end BoundaryDomains.Compiler

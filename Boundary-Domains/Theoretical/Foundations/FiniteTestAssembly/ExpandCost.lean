import Theoretical.Foundations.FiniteTestAssembly.ExpandCopies
import Theoretical.Inverse.Shortening.ShortList

/-! # Summed defects after eliminating all local auxiliaries -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

theorem summed_defects [Fintype J] [Fintype I] (X : Table V d)
    (Y : J → Table (Links L) d) (hx : Feasible F X) (ht : 0 ≤ t) :
    numerator (family q L) (factor L*t) X ≤ numerator (sectionLaws q L) t (linked X Y) := by
  rw [input_price,short_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [moduleAt,short_total L _ _ ht]
  have hw : Feasible F (X ∘ q.wire j) := fun _ => hx _
  exact Finset.sum_le_sum fun i _ => short_readout L i hw _ ht

end BoundaryDomains.Template

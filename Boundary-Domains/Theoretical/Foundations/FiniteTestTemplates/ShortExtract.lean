import Theoretical.Foundations.FiniteTestTemplates.AcrossBlocks
import Theoretical.Foundations.FiniteTestTemplates.PickEquation
import Theoretical.Inverse.Shortening.ShortList

/-! # A lower bound on the cost in one block -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : J → Clause V) (X : Table (Primary V) d)
  (Y : Index V J → Table (Bundle (equations laws)) d)

theorem input_sheet (hx : Feasible F X) (j : Index V J) (ht : 0 ≤ t) :
    badCount (eval (X ∘ Sum.inl) (presentation q j)) (factor laws*t) ≤
      numerator (shorten laws) t (sheet q X Y j) := by
  rw [← selected q X j,sheet,short_total laws _ _ ht]
  have hh : Feasible F (X ∘ plug q j) := fun _ => hx _
  exact (short_readout laws (choice q j) hh _ ht).trans
    (Finset.single_le_sum (f := fun i => (equations laws i).charge (X ∘ plug q j)
      (restrict (equations laws) (Y j) i) t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (choice q j)))

theorem loaded_bound [Fintype V] [Fintype J] (hx : Feasible F X) (ht : 0 ≤ t) :
    numerator (presentation q) (factor laws*t) (X ∘ Sum.inl) ≤
      numerator (stacked q (shorten laws)) t (blocks X Y) := by
  rw [total_sheet]
  exact Finset.sum_le_sum fun j _ => input_sheet q X Y hx j ht

end BoundaryDomains.Template

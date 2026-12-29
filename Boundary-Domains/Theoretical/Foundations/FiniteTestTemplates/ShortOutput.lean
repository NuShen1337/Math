import Theoretical.Foundations.FiniteTestTemplates.IdleEquation
import Theoretical.Foundations.FiniteTestTemplates.AcrossBlocks
import Theoretical.Inverse.Shortening.ShortList

/-! # Extending a shared solution to all private auxiliary wires -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem private_values {X : Table Port d} (hx : Feasible .complex X)
    (h : ∀ i, eval X (laws i) = 0) :
    ∃ Y : Table (Bundle (equations laws)) d, Feasible .complex Y ∧
      numerator (shorten laws) 0 (joined X Y) = 0 := by
  choose Y hy he using fun i => short_write laws i hx (le_refl 0)
  refine ⟨together Y,together_feasible hy,?_⟩
  rw [short_total laws _ _ le_rfl]
  apply Finset.sum_eq_zero
  intro i _
  have hu := he i
  rw [mul_zero,h,badCount_zero (norm_zero.le)] at hu
  exact Nat.eq_zero_of_le_zero hu

theorem load_stencil [Fintype V] [Fintype J] {q : J → Clause V}
    (h : HasModel .complex (presentation q) d) :
    ∃ Z, Feasible .complex Z ∧
      numerator (stacked q (shorten laws)) 0 (Z : Table _ d) = 0 := by
  obtain ⟨X,hx,he⟩ := h
  have hh (j : Index V J) : Feasible .complex (extra X ∘ plug q j) :=
    fun _ => extra_feasible hx _
  choose Y hy hz using fun j => private_values (hh j) (lifted_laws he j)
  refine ⟨blocks (extra X) Y,feasible_blocks _ _ (extra_feasible hx) hy,?_⟩
  rw [total_sheet]
  exact Finset.sum_eq_zero fun j _ => hz j

end BoundaryDomains.Template

import Theoretical.Foundations.FiniteTestTemplates.BaseOperator
import Theoretical.Foundations.FiniteTestTemplates.PickEquation

/-! # All unselected tests hold at the anchor values -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {q : J → Clause V} {X : Table (Option V) d}

theorem anchor_value (h : ∀ j, eval X (presentation q j) = 0) :
    eval X (signal none) = 1 := by
  have hu := h (.inr none)
  rw [presentation,difference_iff] at hu
  simpa [eval] using hu

theorem idle_zero (h : eval X (signal none) = 1) (i : Kind) :
    eval (extra X ∘ idle) (laws i) = 0 := by
  let T := extra X ∘ idle
  have h1 : eval T (signal .unit) = 1 := h
  have h2 : eval T (signal .augend) = 1 := h
  have h3 : eval T (signal .addend) = 1 := h
  have h4 : eval T (signal .input) = 1 := h
  have h5 : eval T (signal .inverse) = 1 := h
  change eval T (laws i) = _
  cases i <;> rw [laws,difference_iff]
  · rfl
  · rw [h1,eval,Rat.cast_one,one_smul]
  · rw [eval,h2,h3]
    exact (signal_two X).symm
  · rw [eval,eval,h4,h5,one_mul,Rat.cast_one,one_smul]

theorem lifted_laws (h : ∀ j, eval X (presentation q j) = 0) (j : Index V J) (i : Kind) :
    eval (extra X ∘ plug q j) (laws i) = 0 := by
  by_cases he : i = choice q j
  · rw [he,selected]
    exact h j
  · rw [unchanged q _ j i he]
    exact idle_zero (anchor_value h) i

end BoundaryDomains.Template

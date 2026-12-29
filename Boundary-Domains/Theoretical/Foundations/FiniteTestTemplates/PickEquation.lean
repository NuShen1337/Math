import Statement.Foundations.FiniteTestTemplates.UnitBlock

/-! # Every input test occurs in one copy of the stencil -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : J → Clause V) (X : Table (Primary V) d)

theorem selected (j : Index V J) :
    eval (X ∘ plug q j) (laws (choice q j)) = eval (X ∘ Sum.inl) (presentation q j) := by
  rcases j with (⟨i,j⟩|(_|j))
  · rfl
  · rfl
  · simp only [choice,plug,presentation]
    cases q j <;> rfl

theorem unchanged (j : Index V J) (i : Kind) (h : i ≠ choice q j) :
    eval (X ∘ plug q j) (laws i) = eval (X ∘ idle) (laws i) := by
  rcases j with (⟨a,b⟩|(_|j))
  · cases i <;> first | rfl | exact False.elim (h rfl)
  · rfl
  · simp only [choice,plug] at *
    cases he : q j <;> rw [he] at h <;> cases i <;> first | rfl | exact False.elim (h rfl)

theorem covers_primary (u : Primary V) :
    ∃ j : Index V J, ∃ a, plug q j a = u := by
  rcases u with i|⟨⟩
  · exact ⟨.inl (i,none),.left,rfl⟩
  · exact ⟨.inr none,.total,rfl⟩

theorem covers_registers (u : Registers V J U) :
    ∃ j : Index V J, ∃ a, attach q j a = u := by
  rcases u with i|⟨j,v⟩
  · obtain ⟨j,a,rfl⟩ := covers_primary q i
    exact ⟨j,.inl a,rfl⟩
  · exact ⟨j,.inr v,rfl⟩

end BoundaryDomains.Template

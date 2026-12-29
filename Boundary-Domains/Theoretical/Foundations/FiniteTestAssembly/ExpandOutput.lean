import Theoretical.Foundations.FiniteTestAssembly.ExpandCopies
import Theoretical.Inverse.Shortening.ShortList

/-! # Every exact solution extends to all shortened copies -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

variable [Fintype I]

theorem local_lift {X : Table W d} (hx : Feasible .complex X)
    (h : ∀ i, eval X (L i) = 0) :
    ∃ Y : Table (Links L) d, Feasible .complex Y ∧
      numerator (shorten L) 0 (joined X Y) = 0 := by
  choose Y hy he using fun i => short_write L i hx (le_refl 0)
  refine ⟨together Y,together_feasible hy,?_⟩
  rw [short_total L _ _ le_rfl]
  apply Finset.sum_eq_zero
  intro i _
  have hu := he i
  rw [mul_zero,h,badCount_zero (norm_zero.le)] at hu
  exact Nat.eq_zero_of_le_zero hu

theorem family_lift [Fintype J] (h : HasModel .complex (family q L) d) :
    ∃ Z, Feasible .complex Z ∧ numerator (sectionLaws q L) 0 (Z : Table _ d) = 0 := by
  obtain ⟨X,hx,he⟩ := h
  have hh (j : J) : Feasible .complex (X ∘ q.wire j) := fun _ => hx _
  have hw (j : J) (i : I) : eval (X ∘ q.wire j) (L i) = 0 := by
    rw [← eval_rename]
    exact he (j,i)
  choose Y hy hz using fun j => local_lift L (hh j) (hw j)
  refine ⟨linked X Y,feasible_link hx hy,?_⟩
  rw [short_sum]
  exact Finset.sum_eq_zero fun j _ => hz j

end BoundaryDomains.Template

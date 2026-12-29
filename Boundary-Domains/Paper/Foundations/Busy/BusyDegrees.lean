import Paper.Foundations.Busy.ProductQuery
import Paper.Foundations.Busy.BoundSignal

/-! # Both dimension functions have the halting degree -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem busy_degree {F : Samples} (h : Separated F) (q : Computes Zero query)
    (b : Aim) : SameDegree (F.D b) jump := by
  refine ⟨h.eventual_solver q (a:=0) Run.oracle ?_,h.maximum_run q b⟩
  intro n _
  cases b
  · exact le_rfl
  · exact h.near_le_hit n

end BoundaryDomains.Effective

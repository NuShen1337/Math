import Theoretical.Inverse.FiniteControl.LoopPath

/-! # Compilation preserves elapsed time and every non-silent label -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem Exec.through (h : Exec p s t n w) : Through (block p) s t n w := by
  induction h with
  | atom => exact through_single _ _ _ _
  | seq _ _ h₁ h₂ => exact h₁.serial h₂
  | done hi => exact through_exit hi _
  | more hi _ _ h₁ h₂ => exact through_next hi h₁ h₂

end BoundaryDomains.Counter

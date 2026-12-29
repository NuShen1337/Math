import Theoretical.Inverse.Printer.InitialCursor

/-! # The test polynomial and the test written on the tape -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

variable (g : Core → R) (c : Cursor)

theorem load_check (a : Action) : value (loadAt g c) (checkCell a)=inspect g (see c a) := by
  cases a <;> simp only [see,inspect,checkCell,value_zero,value_sub]
  all_goals first | rfl | rw [mul_sub]; rfl

theorem Printed.dated {f : ℕ → Mark} {T : ℕ → ℕ} (h : Printed f T) (b : Bool) :
    Dated (convert b f) T := by
  refine ⟨h.inc,fun i => ⟨h.start i,h.next i,h.before i,?_⟩⟩
  rw [at_end h.inc]
  exact h.last i

end BoundaryDomains.Controller

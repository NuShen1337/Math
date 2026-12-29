import Theoretical.Inverse.CounterPath.ActionRows
import Theoretical.Inverse.Counter.NextRegister

/-! # The exact step equation at the current instruction -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

variable [DecidableEq Q] [DecidableEq K] (C : Machine Q K) (T : TableCode Q V J)
    (f : ℕ → V → R) (t : ℕ)

theorem command_exact (i : Ctrl Q K) :
    value (combine (follow C f t) (follow C f (t+1))) (command C (C.line t) i) =
    follow C f (t+1) (register i) := by
  cases i with
  | inl q => rw [value_command,C.target_at]; rfl
  | inr i =>
    rw [value_gain]
    change scalar (R:=R) _ * scalar (dyad ((C.state t).2 i))=scalar (dyad ((C.state (t+1)).2 i))
    rw [← scalar_mul,C.gain_at]

theorem row_exact (v : V) (i : Tests Q K J) :
    value (combine (follow C f t) (follow C f (t+1))) ((panel C T v).step i)=0 ∨
    ∃ j, value (combine (follow C f t) (follow C f (t+1))) ((panel C T v).step i) =
      value (combine (f t) (f (t+1))) (T (C.line t) j) := by
  rcases i with i|⟨b,j⟩
  · exact Or.inl (check_exact C f t i)
  simp only [panel,value_prod,selectors_exact]
  by_cases he : b=C.line t
  · subst b
    simp only [↓reduceIte,mul_one]
    cases j with
    | inl i =>
      left
      rw [value_control,command_exact,sub_self]
    | inr i =>
      right
      exact ⟨i,value_data _ _ _ _ _ _⟩
  · left
    simp only [he,↓reduceIte,mul_zero]

end BoundaryDomains.Controller

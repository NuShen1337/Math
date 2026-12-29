import Theoretical.Inverse.Counter.PickValues

/-! # A guarded control equation and a guarded data equation -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

theorem value_rename (f : V → R) (g : I → V) (e : Expr I) :
    value f (rename g e) = value (fun i => f (g i)) e := by
  induction e with
  | const q => rfl
  | var i => rfl
  | add e a he ha => exact congrArg₂ (·+·) he ha
  | mul e a he ha => exact congrArg₂ (·*·) he ha
  | adj e he => exact congrArg star he

variable [DecidableEq Q] [DecidableEq K]
  (C : Machine Q K) (T : TableCode Q V J) (g h : Panel Q K V → R) (b : Q × Bool)

theorem value_control (i : Ctrl Q K) :
    value (combine g h) (rowExpr C T b (.inl i)) =
      h (register i)-value (combine g h) (command C b i) := by
  rw [rowExpr,value_sub]
  rfl

theorem value_data (j : J) :
    value (combine g h) (rowExpr C T b (.inr j)) = value (combine (ports g) (ports h)) (T b j) := by
  rw [rowExpr,value_rename]
  rfl

theorem value_command (q : Q) :
    value (combine g h) (command C b (.inl q)) = scalar (if q=C.target b then 1 else 0) := by rfl

theorem value_gain (i : K) :
    value (combine g h) (command C b (.inr i)) = scalar (C.gain b i)*g (register (.inr i)) := by rfl

end BoundaryDomains.Controller

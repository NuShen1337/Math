import Theoretical.Inverse.Printer.ActEffect
import Theoretical.Inverse.Printer.ReadTest

/-! # Verification of the entire printed word -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

variable (b : Bool) (f : ℕ → Mark) (n : ℕ) (g : Core → R)

theorem walk_output (j : ℕ) :
    walk (convert b f) n g j = loadAt g (observe f n j) := by
  induction j with
  | zero => exact load_initial _ _ _
  | succ j ih =>
    funext i
    rw [walk,ih,observe]
    exact load_move g _ _ _ _

theorem computed_output (j : ℕ) :
    computed (convert b f) n g j=inspect g (query f n j) := by
  rw [computed,walk_output]
  exact load_check _ _ _

theorem earned_output (j : ℕ) :
    earned (convert true f) n g j=pool g (observe f n j).count := by
  rw [earned,walk_output]
  rfl

theorem earned_choice (j : ℕ) :
    earned (convert false f) n g j=g keyP := by
  rw [earned,walk_output]
  rfl

end BoundaryDomains.Controller

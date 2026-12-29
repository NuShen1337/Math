import Theoretical.Inverse.Printer.InitialCursor

/-! # The cursor transition evaluates to the prescribed register update -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

variable (g : Core → R) (c : Cursor)

theorem add_post :
    value (loadAt g c) (.add (get .total) raised)=pool g (c.count+1) := by
  unfold pool
  rw [sum_range_succ]
  rfl

theorem load_change (a : Action) (i : Aux) :
    value (loadAt g c) (changeCell a i)=recordAt g (advance c a) i := by
  cases a <;> cases i <;> first | rfl | skip
  all_goals simp only [advance,changeCell,recordAt,value_one,value_zero]
  all_goals first
    | rfl
    | exact (pow_succ _ _).symm
    | exact (mass_succ _).symm
    | exact add_to_avg _ _ _
    | exact add_post _ _
    | simp [dyad,scalar_one,massAt,sumOf]

theorem load_move (a : Mark) (b : Bool) (i : Cell Aux) :
    value (loadAt g c) ((instruction b a).change i)=loadAt g (advance c a.act) i := by
  cases i with
  | inl i => rfl
  | inr i => exact load_change g c _ _

end BoundaryDomains.Controller

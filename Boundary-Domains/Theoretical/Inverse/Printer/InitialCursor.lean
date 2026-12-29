import Statement.Inverse.Printer.TempData
import Theoretical.Inverse.ClockProgram.FormEvaluation
import Theoretical.Inverse.Counter.RealEntry
import Theoretical.Inverse.Timetable.TimesCover

/-! # Initial values and invariants for the dyadic registers -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

variable (g : Core → R)

theorem load_initial (b : Bool) (a : Mark) : (instruction b a).load g = loadAt g initial := by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> simp [instruction,Op.load,loadAt,recordAt,feed,initial,massAt,dyad,
      scalar_one,scalar_zero,sumOf,pool]

omit [StarRing R] in
theorem mass_succ (n : ℕ) : scalar (R:=R) (dyad (n+1))=scalar (dyad n)*scalar (1/2) := by
  rw [dyad,pow_succ,dyad,scalar_mul]

theorem add_to_avg (l : List ℕ) (j : ℕ) :
    scalar (1/2)*(massAt l*sumOf g l+massAt l*look g j) =
    massAt (j::l)*sumOf g (j::l) := by
  rw [← mul_add,← mul_assoc,add_comm (sumOf g l)]
  have hm : (scalar (R:=R) (1/2))*massAt l=massAt (j::l) := by
    rw [massAt,massAt,List.length_cons,dyad,dyad,pow_succ',scalar_mul]
  rw [hm]
  simp [sumOf]

end BoundaryDomains.Controller

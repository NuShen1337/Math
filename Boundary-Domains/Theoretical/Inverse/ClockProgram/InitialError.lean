import Theoretical.Inverse.ClockProgram.WireRead

/-! # The equations of the simulated sequence with explicit tolerances -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

open RankRing

variable [Algebra ℂ R] {p : ℚ} {M : Local V I J} {k : ℕ} {f : Code V → R}

theorem combine_read (f : Code V → R) (t : ℕ) :
    (fun v => readAt (split f) t (Paired f v)) =
      combine (trajectory f t) (trajectory f (t+1)) := by
  funext i
  rcases i with ⟨_|_,v⟩ <;> rfl

theorem Tested.snapshot (h : Tested D M p r f) (l : Law D p r (split f)) :
    Snapshot D M r (trajectory f) := by
  constructor
  · intro i
    rw [← wire_first M p f i]
    exact h _
  · intro t j
    rw [← combine_read]
    apply l.read_test h.commute t
    rw [← wire_step M p f j]
    exact h _

end BoundaryDomains.Controller

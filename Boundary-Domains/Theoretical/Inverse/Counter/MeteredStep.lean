import Theoretical.Inverse.Counter.CommandBounds

/-! # Every printed row is tested in the original algebra at its actual time -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

variable [Fintype Q] [Fintype K] [Fintype J] [DecidableEq Q] [DecidableEq K]
  {C : Machine Q K} {T : TableCode Q V J} {v : V} {Z' : ℕ → Panel Q K V → R}

theorem emitted (h : Snapshot D (panel C T v) r Z') (hr : 0 ≤ r) :
    Seen D C T (4*sizeCode C T v*r) (memory Z') := by
  intro t j
  have he := active_rows (snapshot_state h hr t) (snapshot_error h hr t) (.inr j)
  rw [value_data] at he
  exact he.trans (by exact le_of_eq (by ring))

end BoundaryDomains.Controller

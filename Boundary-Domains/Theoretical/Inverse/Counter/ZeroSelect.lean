import Theoretical.Inverse.Counter.RealEntry
import Theoretical.Inverse.Counter.CounterValue

/-! # A nonzero counter forces the selector to vanish -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

omit [Algebra ℂ R] in
theorem sub_error (h : D.Close x A B) (g : D.rk (X*(1-A)) ≤ x) :
    D.rk (X*(1-B)) ≤ 2*x := by
  have he := ((D.near (1:R) le_rfl).sub h).left X
  simpa only [zero_add,← two_mul] using keep_left he g

theorem nonzero_bit (hn : n ≠ 0) (h : D.Close x A (scalar (dyad n)))
    (g : D.rk (X*(1-A)) ≤ x) : D.rk X ≤ 2*x := by
  have hv := sub_error h g
  rw [← scalar_one,← scalar_sub] at hv
  exact drop_scalar (by linarith [dyad_small hn] : 1-dyad n ≠ 0) hv

end BoundaryDomains.Controller

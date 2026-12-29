import Theoretical.Inverse.RateClock.ChainError
import Theoretical.Inverse.RateClock.ScalarForm
import Theoretical.Inverse.Neutral.ClockLower

/-! # Ordered descent from a zero-price program -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem ladder_descent (hr : 0 ≤ (r:ℝ)) (ht : 0 ≤ t) {X : Table (Wire h) d}
    (hx : Feasible F X) (he : ∀ j, ‖eval X (ladder h k r j)‖ ≤ t) :
    ∃ y, Descent (radix h) d k (r:ℝ) (error h t) y := by
  let a := fun (i : Fin (h+1)) => Ordered.values (read_pos hx i).1.posSemidef.isHermitian
  refine ⟨_,chain_descent a ht (value_window (read_pos hx 0).1 (read_pos hx 0).2) ?_ ?_⟩
  · intro i
    have h₁ := read_pos hx i.castSucc
    have h₂ := read_pos hx i.succ
    exact outer_step _ _ (by positivity) (block_comparison h₁.1.posSemidef.isHermitian
      h₂.1 h₂.2 h₂.1.posSemidef.isHermitian
      ⟨rotation (row X i.castSucc),rotate_unitary (row_feasible hx _)⟩ (stage_bound he i))
  · have hs := he (.inl ())
    rw [close_eval] at hs
    exact form_compare (read_pos hx 0).1 (read_pos hx 0).2 (read_pos hx _).1 hr hs

end BoundaryDomains.Rates

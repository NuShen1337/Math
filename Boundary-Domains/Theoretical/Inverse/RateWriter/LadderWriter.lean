import Theoretical.Inverse.RateWriter.CloseStages
import Theoretical.Inverse.RateWriter.EmitStages
import Theoretical.Inverse.Neutral.ClockLower

/-! # One table simultaneously bounds strict rank loss and full-score tolerance -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem ladder_assignment (F : Coeff) (hh : 0 < h) (hk : 0 < k)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    ∃ X : Table (Wire h) (8*(radix h)^n), Feasible F X ∧
      numerator (ladder h k r) 0 X ≤ 8 ∧
      ∀ j, ‖eval X (ladder h k r j)‖ ≤ signal (radix h) k r n := by
  obtain ⟨X,hX,hs,he⟩ := emit_rows F hr hr' h k n
  obtain ⟨hb,hn⟩ := close_bounds hh hk hr hr' n
  have h₀ : eval X (ladder h k r (.inl ())) =
      display (fun j => layer h k r n (Fin.last h) j - r*(layer h k r n 0 j)^k) := by
    rw [close_eval,hs,hs,display_pow,display_smul,display_sub]
  refine ⟨X,hX,?_,?_⟩
  · rw [numerator,sum_eq_single (.inl ())]
    · rw [h₀,badCount_at_zero]
      exact hb
    · rintro (u|⟨i,s⟩) _ hj
      · exact (hj (by cases u; rfl)).elim
      · rw [ladder,he,badCount_at_zero,rank_zero]
    · simp
  · rintro (⟨⟩|⟨i,s⟩)
    · rw [h₀]
      exact hn
    · rw [ladder,he,norm_zero]
      exact (signal_range hr hr' _ _ _).1

end BoundaryDomains.Rates

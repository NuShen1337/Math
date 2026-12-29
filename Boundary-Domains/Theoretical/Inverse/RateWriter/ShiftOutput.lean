import Theoretical.Inverse.RateWriter.ExactShuffle
import Theoretical.Inverse.RateClock.LadderEval

/-! # Vanishing of all four residual blocks -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem stage_zero {X : Table (Wire h) d} (i : Fin h) (he : residual X i = 0)
    (s : Sides) : eval X (test i s) = 0 := by
  have hs := (stage_eval X i).trans he
  have h₀ : (0 : Square (d+d)) = quad (0 : Square d) 0 0 0 := by
    rw [← quad_pair]
    exact (map_zero diagonalPair).symm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := quad_inj (hs.trans h₀)
  rcases s with ⟨_|_,_|_⟩
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

end BoundaryDomains.Rates

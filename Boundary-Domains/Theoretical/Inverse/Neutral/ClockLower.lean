import Theoretical.Inverse.Neutral.ClockNorm
import Theoretical.Inverse.Neutral.ClockResidual
import Theoretical.Inverse.Programs.ProgramPrice
import Theoretical.Foundations.RankObstruction.Integral
import Theoretical.Foundations.Costs.OptimalCut

/-! # Zero price is equivalent to a uniform bound on the actual residuals -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem count_vanish (ht : 0 ≤ t) : badCount A t = 0 ↔ ‖A‖ ≤ t := by
  refine ⟨fun h => ?_,badCount_zero⟩
  obtain ⟨B,hb,he⟩ := (best_correction A ht).1
  have h0 : B = 0 := by
    by_contra hn
    exact (positive_rank_of_ne_zero hn).ne (he.trans h).symm
  simpa [h0] using hb

theorem no_charge {V J : Type} [Fintype J] (L : J → Expr V) (ht : 0 ≤ t)
    (hd : 0 < d) :
    price F L d t = 0 ↔ ∃ X : Table V d, Feasible F X ∧ ∀ j, ‖eval X (L j)‖ ≤ t := by
  constructor
  · intro he
    obtain ⟨X,hX,h⟩ := price_attained F L d t
    have h₀ := (div_eq_zero_iff.mp (h.trans he)).resolve_right (by positivity)
    have hn : numerator L t X = 0 := by exact_mod_cast h₀
    exact ⟨X,hX,fun j => (count_vanish ht).mp (sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _ ) |>.mp hn j (mem_univ _))⟩
  · rintro ⟨X,hX,he⟩
    have h : numerator L t X = 0 := sum_eq_zero fun j _ => badCount_zero (he j)
    exact le_antisymm ((price_le L t hX).trans (by simp [h])) (price_nonneg _ _ _ _)

theorem residual_bound {X : Input d} (h : Feasible F X)
    (he : ∀ j, ‖eval X (neutral p q j)‖ ≤ t) :
    ‖blockError p q (defect (X 0)) (defect (X 1)) ⟨_,rotate_unitary h⟩‖ ≤ 2*t := by
  rw [comparison_value h]
  exact quad_norm (he _) (he _) (he _) (he _)

end BoundaryDomains.Clock

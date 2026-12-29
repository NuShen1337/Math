import Theoretical.Inverse.SpectralCuts.CutErrors
import Theoretical.Inverse.TraceConvergence.RisingLimits

/-! # Trace convergence of continuous cuts -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B : R} {m n : ℕ}

theorem FiniteFactor.cut_increase (F : FiniteFactor τ) (ha : 0 ≤ A)
    (h : m ≤ n) : squareTwo τ (softCut A n - softCut A m) ≤
      (τ (softCut A n)).re - (τ (softCut A m)).re := by
  have hd := F.square_le_trace (sub_nonneg.mpr (softCut_mono ha h))
    ((sub_le_self _ (softCut_nonneg ha m)).trans (softCut_le A n))
  rwa [F.trace_sub,Complex.sub_re] at hd

theorem FiniteFactor.cut_ball (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (ha : 0 ≤ A) (n : ℕ) : InBall τ (softCut A n) := by
  rw [← F.leftNorm_ball,← hn,CStarAlgebra.norm_le_one_iff_of_nonneg _ (softCut_nonneg ha n)]
  exact softCut_le A n

theorem FiniteFactor.cut_converges (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (ha : 0 ≤ A) : ∃ S, InBall τ S ∧ LimitTwo τ (softCut A) S := by
  apply F.ball_limit (F.cut_ball hn ha)
  exact F.rising_cauchy (fun n => (τ (softCut A n)).re)
    (fun n => F.trace_upper (softCut_le A n)) (fun _ _ h => F.cut_increase ha h)

theorem FiniteFactor.cut_absorbs (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (ha : 0 ≤ A) : LimitTwo τ (fun n => A * softCut A n) A := by
  refine squeeze_zero (fun _ => nonneg_length _ _) (fun n => ?_) cutLevel_tendsto
  rw [F.length_diff]
  exact (F.length_le_leftNorm _).trans ((hn _).symm.trans_le (softCut_residual ha n))

theorem FiniteFactor.above_limit (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (ha : 0 ≤ A) : LimitTwo τ (aboveCut A) A := by
  refine squeeze_zero (fun _ => nonneg_length _ _) (fun n => ?_) cutLevel_tendsto
  rw [F.length_diff]
  exact (F.length_le_leftNorm _).trans ((hn _).symm.trans_le (aboveCut_residual ha n))

end BoundaryDomains.Tracial

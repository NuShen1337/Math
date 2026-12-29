import Statement.Foundations.GameLoss.PatchedRows
import Theoretical.Bounds.Weights.Ports
import Theoretical.Foundations.RankObstruction.Integral

/-! # One-sided subspace distance and Frobenius cost -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Bounds
open scoped ComplexOrder

theorem energy_at_rank (A : Square d) : energy A ≤ (A.rank:ℝ)*‖A‖^2 := by
  have h := psd_trace_le_rank_norm (posSemidef_conjTranspose_mul_self A)
  rw [rank_conjTranspose_mul_self,l2_opNorm_conjTranspose_mul_self,← sq] at h
  exact h

theorem pair_unit (hp : IsProjection P) : pair P 1 = P.rank := by
  rw [pair,hp.hermitian,Matrix.mul_one,hp.trace_eq_rank]
  simp

theorem repaired_energy (hp : IsProjection P) (hq : IsProjection Q)
    (hr : Q.rank = P.rank) (he : ‖(1-Q)*P‖^2 ≤ ε) :
    energy (Q-P) ≤ (Q.rank:ℝ)*(2*ε) := by
  have hm : energy ((1-Q)*P) ≤ (P.rank:ℝ)*ε := by
    refine (energy_at_rank _).trans ?_
    exact mul_le_mul (by exact_mod_cast rank_mul_le_right (1-Q) P) he
      (sq_nonneg _) (Nat.cast_nonneg _)
  rw [overlap (complement hq) hp,Bounds.pair_comm,pair_sub,pair_unit hp,Bounds.pair_comm P Q] at hm
  rw [energy_diff,projection_energy hp,projection_energy hq,hr]
  linarith

theorem raw_edge (hp : IsProjection P) (hq : IsProjection Q) (he : ‖P*Q‖ ≤ z) :
    pair P Q ≤ (d:ℝ)*z^2 := by
  rw [← overlap hp hq]
  have ht : (P*Q).rank ≤ d := by simpa using Matrix.rank_le_card_width (P*Q)
  exact (energy_at_rank _).trans (mul_le_mul (by exact_mod_cast ht)
    (pow_le_pow_left₀ (norm_nonneg _) he 2) (sq_nonneg _) (Nat.cast_nonneg _))

theorem pair_as_trace (hp : IsProjection P) (Q : Square d) :
    pair P Q = (P*Q).trace.re := by
  rw [pair,hp.hermitian]
  rfl

end BoundaryDomains.Saturation

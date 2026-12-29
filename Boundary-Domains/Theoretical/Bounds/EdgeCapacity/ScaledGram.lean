import Statement.Bounds.EdgeCapacity.CornerData
import Theoretical.Foundations.Costs.CountRules

/-! # Removing a nonzero scalar or an isometric embedding does not change rank -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem rank_scale (M : Square s) {a : ℂ} (ha : a ≠ 0) : (a • M).rank = M.rank := by
  have h := badCount_scalar M ha (le_refl (0 : ℝ))
  rwa [mul_zero,badCount_at_zero,badCount_at_zero] at h

theorem restrict_rank (ht : 0 < t) (ha : Aᴴ*A = (t : ℂ) • (1 : Square s)) (M : Square s) :
    (restrictTo t A M).rank = M.rank := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [restrictTo,rank_scale _ (inv_ne_zero ht')]
  have he : Aᴴ * (A*M*Aᴴ) * A = (t : ℂ) • ((t : ℂ) • M) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ha,Matrix.mul_assoc _ Aᴴ,ha,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]
  apply le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  have h := (rank_mul_le_left (Aᴴ * (A*M*Aᴴ)) A).trans (rank_mul_le_right _ _)
  rwa [he,rank_scale _ ht',rank_scale _ ht'] at h

theorem restrict_trace (ht : 0 < t) (ha : Aᴴ*A = (t : ℂ) • (1 : Square s)) (M : Square s) :
    (restrictTo t A M).trace = M.trace := by
  rw [restrictTo,trace_smul,trace_mul_cycle,ha,Matrix.smul_mul,Matrix.one_mul,trace_smul,
    inv_smul_smul₀ (show (t : ℂ) ≠ 0 by exact_mod_cast ht.ne')]

end BoundaryDomains.Bounds.Capacity

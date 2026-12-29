import Theoretical.Inverse.TraceGate.SlotCount
import Statement.Inverse.FiniteTrace.FactorDataII

/-! # Nested coordinate projections in each matrix algebra -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

open RankRing

theorem initial_projector (d k : ℕ) : IsProjection (zone ℂ d k) := by
  constructor
  · rw [zone,diagonal_conjTranspose]
    congr 1
    funext i
    rw [Pi.star_apply]
    split <;> simp
  · rw [zone,diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp

theorem initial_rank (hk : k ≤ d) : (zone ℂ d k).rank = k := by
  rw [zone,rank_diagonal]
  simp only [ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not]
  exact slot_count hk

theorem initial_product (d : ℕ) (hk : k ≤ m) :
    zone ℂ d m * zone ℂ d k = zone ℂ d k := by
  rw [zone,zone,diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i.val < k
  · simp [hi,lt_of_lt_of_le hi hk]
  · simp [hi]

end BoundaryDomains.Tracial

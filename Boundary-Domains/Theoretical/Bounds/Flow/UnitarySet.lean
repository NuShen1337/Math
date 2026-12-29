import Statement.Bounds.Flow.FlowData
import Theoretical.Bounds.Compression.Energy
import Theoretical.Bounds.Continuation.ContinuePath
import Theoretical.Foundations.Corners.CornerRead

/-! # Compactness of the unitary locus and constancy of a path with zero derivative -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

theorem compact_frames (V : Type) [Fintype V] (d : ℕ) : IsCompact (frames V d) := by
  have hc : IsClosed (frames V d) := by
    change IsClosed {U : Table V d | ∀ i, (U i)ᴴ * U i = 1}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      ((continuous_apply i).matrix_conjTranspose.matrix_mul (continuous_apply i)) continuous_const
  refine (isCompact_closedBall (0 : Table V d) 1).of_isClosed_subset hc ?_
  intro U hU
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => frame_contraction (hU i)

theorem initially_constant {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : ℝ → Y} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t ∈ Set.Icc 0 a, HasDerivAt g 0 t) : g a = g 0 := by
  rcases ha.eq_or_lt with h0|ha
  · rw [← h0]
  have hf : DifferentiableOn ℝ g (Set.Icc 0 a) :=
    fun t ht => (h t ht).differentiableAt.differentiableWithinAt
  refine (convex_Icc (0:ℝ) a).is_const_of_fderivWithin_eq_zero hf ?_
    (Set.right_mem_Icc.mpr ha.le) (Set.left_mem_Icc.mpr ha.le)
  intro t ht
  rw [(h t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ha t ht)]
  simp

end BoundaryDomains.Bounds.Flow

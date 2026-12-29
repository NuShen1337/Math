import Theoretical.Inverse.FiberSum.FiberSquares
import Theoretical.Inverse.FiberSum.HermitianCut

/-! # Rounding the projections of an entire fiber at once -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem sum_round [Fintype W] [NeZero d] (hz : 0 ≤ z) (P : Table W d)
    (hp : ∀ i, IsProjection (P i)) (he : ∀ i j, i ≠ j → ‖P i*P j‖ ≤ z) :
    ∃ A : Square d, IsProjection A ∧ ‖(∑ i, P i)-A‖ ≤ 2*(Fintype.card W:ℝ)^2*z := by
  have hh : (∑ i, P i)ᴴ = ∑ i, P i := by
    rw [conjTranspose_sum]
    exact sum_congr rfl fun i _ => (hp i).hermitian
  obtain ⟨A,ha,hb⟩ := hermitian_cut hh
  refine ⟨A,ha,?_⟩
  rw [mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left (sum_error hz P hp he) (by norm_num))

end BoundaryDomains.Minimum

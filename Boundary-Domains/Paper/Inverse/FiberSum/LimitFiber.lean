import Paper.Inverse.FiberSum.CollapseFiber
import Paper.Foundations.Resources.Queries

/-! # The transposed fibers satisfy the same estimates with the same order -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem transpose_optimum [Fintype W] (H : W → W → Prop) (V : Type) [Fintype V]
    (hd : 0 < d) (hz : 0 ≤ z) :
    optimum .complex (along H V) d z ≤ optimum .complex H d (distortion V*z) + leakage W V*z := by
  obtain ⟨P,hp,he⟩ := optimum_attained .complex (along H V) d hz
  rw [← he,← swap_score P]
  exact (swapped hp).le_optimum.trans (collapse_optimum H V hd hz)

theorem distortion_nonneg (W : Type) [Fintype W] : 0 ≤ distortion W := by
  unfold distortion
  positivity

theorem leakage_nonneg (V W : Type) [Fintype V] [Fintype W] : 0 ≤ leakage V W := by
  unfold leakage
  positivity

end BoundaryDomains.Minimum

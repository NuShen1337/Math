import Paper.Inverse.GraphMinimum.SlotPrice
import Paper.Inverse.FiberSum.LimitFiber

/-! # Recovering both scores from a single assignment -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem meet_read [Fintype V] [Fintype W] (G : V → V → Prop) (H : W → W → Prop)
    (hd : 0 < d) (hz : 0 ≤ z) (hu : z ≤ 1/2) :
    (Fintype.card (V × W):ℝ) - price .complex (meetList G H) d z ≤
      optimum .complex G d (distortion W*z) + leakage V W*z ∧
    (Fintype.card (V × W):ℝ) - price .complex (meetList G H) d z ≤
      optimum .complex H d (distortion V*z) + leakage W V*z := by
  obtain ⟨hl,hr⟩ := both_bills (fiber G W) (along H V) hd hz hu
  exact ⟨hl.trans (collapse_optimum G W hd hz),hr.trans (transpose_optimum H V hd hz)⟩

end BoundaryDomains.Minimum

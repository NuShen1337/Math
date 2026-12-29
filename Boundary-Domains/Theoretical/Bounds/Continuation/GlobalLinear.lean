import Theoretical.Bounds.Continuation.PicardWindow
import Theoretical.Bounds.Continuation.TimedPath

/-! # Nonautonomous systems with a uniform Lipschitz bound -/

noncomputable section
namespace BoundaryDomains.Bounds.Continuation

open Metric Filter Set
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f : X → X} {K : Set X} {a b t h : ℝ} {x : X}

open scoped NNReal

theorem global_linear [CompleteSpace X] {L : ℝ≥0} {A : ℝ → X → X}
    (hl : ∀ t, LipschitzWith L (A t)) (hz : ∀ t, A t 0 = 0)
    (hc : ∀ x, Continuous fun t => A t x) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ∀ t ≥ 0, HasDerivAt γ (A t (γ t)) t := by
  let h := 1 / (4*(L:ℝ)+1)
  have hh : 0 < h := by unfold h;positivity
  have hb : 4*(L:ℝ)*h ≤ 1 := by
    unfold h
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  exact timed_curve hh (local_linear hl hz hc hh hb) x

end BoundaryDomains.Bounds.Continuation

import Theoretical.Inverse.EffectiveSwitch.InputAgreement
import Statement.Inverse.CostSwitching.SwitchCosts
import Theoretical.Inverse.JointCosts.ProgramWindows
import Paper.Inverse.JointCosts.SwitchOrders

/-! # The two computed inputs give independent cost layers -/

namespace BoundaryDomains.CodeGraph

open Joint Program
open scoped Classical

variable {D : Diagram} {q : ℕ} {u K ρ : ℝ}

theorem Input.arithmetic_layer (A : Input) (L : Clock.Curve)
    (hu : ∀ F, best F A.expr 0 = u) (h : Compiled A.arithmetic.expr D.G q K ρ) :
    CostLayer L D.G q u 0 := by
  change Compiled (Program.arithmetic A.expr) D.G q K ρ at h
  obtain ⟨hr,hc,_⟩ := arithmetic_switch A.expr (hu .rational)
  exact ⟨by linarith [h.strictValue .rational],by linarith [h.strictValue .complex],
    compiled_cap h,compiled_upper h one_pos (arithmetic_orders L A.expr)⟩

theorem Input.limiting_layer (A : Input) (L : Clock.Curve)
    (hu : ∀ F, best F A.expr 0 = u) (h : Compiled A.limiting.expr D.G q K ρ) :
    CostLayer L D.G q 0 u := by
  have c := A.limiting_compiled h
  have eq (F : Coeff) := (limit_switch_best A.expr F).trans (hu F)
  exact ⟨by linarith [c.strictValue .rational,eq .rational],
    by linarith [c.strictValue .complex,eq .complex],compiled_cap c,
    compiled_upper c one_pos (limiting_orders L A.expr)⟩

end BoundaryDomains.CodeGraph

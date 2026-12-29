import Statement.Inverse.EffectiveSwitch.InputSwitch
import Theoretical.Inverse.EffectiveSwitch.UnitAgreement
import Statement.Inverse.Realization.OrderData
import Statement.Inverse.EffectiveCubic.NumberedGraph

/-! # Changing the finite enumeration of a fixed switch -/

namespace BoundaryDomains.CodeGraph

open Program
open scoped Classical

variable {D : Diagram} {q : ℕ} {u K ρ : ℝ}

theorem retag_cut {W T : Type} (A : Input) {f g : T → Expr W} (e : f = g)
    {d₁ d₂ : DecidableEq W}
    {b₁ : Fintype (A.J ⊕ A.J × @CutRow W T d₁ f)}
    {b₂ : Fintype (A.J ⊕ A.J × @CutRow W T d₂ g)}
    (h : @Compiled _ _ b₁ _ _ (@limitGate _ _ _ _ d₁ A.expr f) D.G q K ρ) :
    @Compiled _ _ b₂ _ _ (@limitGate _ _ _ _ d₂ A.expr g) D.G q K ρ := by
  cases e
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim b₁ b₂
  exact h

theorem Input.limiting_compiled (A : Input)
    (h : Compiled A.limiting.expr D.G q K ρ) :
    Compiled (limitGate A.expr RootTable.unitProgram) D.G q K ρ := by
  exact retag_cut A fixedRows_eq (d₁ := letterEq) (b₁ := A.limiting.finiteJ) h

end BoundaryDomains.CodeGraph

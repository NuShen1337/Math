import Statement.Inverse.EffectiveLayers.NumberedUnion
import Theoretical.Inverse.EffectiveCubic.CodeTransfer

/-! # Transfer from the disjoint union before numbering the vertices -/

namespace BoundaryDomains.CodeGraph

open SimpleGraph

variable {D₁ D₂ D₃ : Diagram} {V : Type} [Fintype V] {X : SimpleGraph V}
  {c B ρ : ℝ}

theorem triple_transfer (h : WindowTransfer (D₁.triple D₂ D₃).G X c B ρ) :
    WindowTransfer ((D₁.G ⊕g D₂.G) ⊕g D₃.G) X c B ρ := by
  let e : (D₁.triple D₂ D₃).G ≃g (D₁.G ⊕g D₂.G) ⊕g D₃.G :=
    graphIso (unionGraph D₁ D₂ D₃) (unionNumber D₁ D₂ D₃)
  exact ⟨h.factor,h.radius,
    fun hz hw hs => h.build hz hw (iso_reaches e.symm hs),
    fun hz hw hs => iso_reaches e (h.read hz hw hs)⟩

end BoundaryDomains.CodeGraph

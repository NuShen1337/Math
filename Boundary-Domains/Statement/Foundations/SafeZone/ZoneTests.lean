import Statement.Foundations.Safe.SafeClass

/-! # The three comparisons restricted to the clipping class -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

def UnitGraph.atMost (U : UnitGraph) (δ : ℚ) (G : Graph) : Prop :=
  U.zone G ∧ G.v ≤ (δ:ℝ)

def UnitGraph.atLeast (U : UnitGraph) (δ : ℚ) (G : Graph) : Prop :=
  U.zone G ∧ (δ:ℝ) ≤ G.v

def UnitGraph.atValue (U : UnitGraph) (δ : ℚ) (G : Graph) : Prop :=
  U.zone G ∧ G.v = (δ:ℝ)

end BoundaryDomains.Effective

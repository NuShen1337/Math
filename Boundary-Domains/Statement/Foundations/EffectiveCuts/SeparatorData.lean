import Statement.Foundations.Safe.PredicatesForCuts

/-! # Separating the connected zero and unit promises -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

def Separates (p : Graph → Prop) : Prop :=
  ∀ T : Graph, T.G.Connected → (T.v = 1 → p T) ∧ (T.v = 0 → ¬p T)

def UnitPromise (T : Graph) : Prop := T.v = 0 ∨ T.v = 1

def HalfAccuracy (f : Graph → ℚ) : Prop :=
  ∀ T : Graph, T.G.Connected → UnitPromise T → |(f T:ℝ) - T.v| < 1/2

end BoundaryDomains.Effective

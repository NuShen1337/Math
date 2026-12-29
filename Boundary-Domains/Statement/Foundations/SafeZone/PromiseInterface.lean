import Statement.Foundations.Safe.SafeClass

/-! # Uniform zero-versus-large promise procedures -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

/-- The two searches are allowed to behave arbitrarily away from the promise.
They need only terminate with the unique correct answer on promised inputs. -/
def GapSolver (U : UnitGraph) (X : Oracle) : Prop :=
  ∃ yes no : Graph → Prop, Lists X yes ∧ Lists X no ∧
    ∀ G, U.zone G → (G.v = 0 → no G ∧ ¬ yes G) ∧ (1 ≤ G.v → yes G ∧ ¬ no G)

end BoundaryDomains.Effective

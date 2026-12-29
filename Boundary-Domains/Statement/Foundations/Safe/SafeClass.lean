import Statement.Foundations.EffectiveCuts.BranchData

/-! # The isomorphism-closed testing class and the common safe window -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

def UnitGraph.zone (U : UnitGraph) (T : Graph) : Prop :=
  ∃ (H : Graph) (k M : ℕ), 0 < k ∧ 0 < M ∧ H.n + k*(U.cap-1) ≤ M ∧
    Nonempty (T.G ≃g (U.branch H k M).G)

def Safe (U : UnitGraph) (X : Oracle) : Prop :=
  ∃ j : ℕ → ℕ, Run X j ∧ ∀ (n : ℕ) (T : Graph), T.n = n → U.zone T → T.B (dyadic (j n)) - T.a ≤ 1

end BoundaryDomains.Effective

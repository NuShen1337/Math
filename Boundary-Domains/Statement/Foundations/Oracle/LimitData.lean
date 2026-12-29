import Statement.Foundations.Oracle.OracleData

/-! # Unrelativized stage approximations -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

/-- Every defined output stabilizes along a computable array. There is no
requirement on stages for an input outside the domain. -/
def Stages (f : ℕ → Part ℕ) : Prop :=
  ∃ u : ℕ × ℕ → ℕ, Run Zero u ∧
    ∀ i y, y ∈ f i → ∃ t, ∀ s ≥ t, u (i,s) = y

end BoundaryDomains.Effective

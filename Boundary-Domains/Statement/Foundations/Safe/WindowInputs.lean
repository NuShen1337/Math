import Statement.Foundations.FiniteTest.OrderQuery
import Mathlib.Data.Nat.Log

/-! # Supplied windows and the restricted solvers -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

/-- The prescribed dyadic window for graphs of order n. -/
def standardWindow (n : ℕ) : ℚ := (1/2:ℚ)^(Nat.clog 2 (4*n))

abbrev WindowInput := Graph × ℚ × ℚ

def SuppliesCaps (X : Oracle) : Prop :=
  ∃ D : WindowInput → ℕ, Run X D ∧ ∀ (G : Graph) (z η : ℚ), 0 < z → 0 < η →
    0 < D (G,z,η) ∧ G.B z - (η:ℝ) ≤ capped .complex G.G.Adj (D (G,z,η)) z

def UnitCaps (X : Oracle) : Prop :=
  ∃ D : Graph → ℕ, Run X D ∧ ∀ T : Graph, 0 < T.n →
    0 < D T ∧ T.B (standardWindow T.n) - 1 ≤
      capped .complex T.G.Adj (D T) (standardWindow T.n)

def SoftCaps (X : Oracle) : Prop :=
  ∃ D : Graph → ℕ, Run X D ∧ ∀ T : Graph, 0 < T.n →
    0 < D T ∧ T.a - 1 ≤ capped .complex T.G.Adj (D T) (standardWindow T.n)

end BoundaryDomains.Effective

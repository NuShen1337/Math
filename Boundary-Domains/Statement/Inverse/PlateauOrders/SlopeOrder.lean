import Statement.Inverse.Construction.SlopeData
import Statement.Inverse.PhaseRates.RateData
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Order budgets for almost optimal quadratic windows -/

noncomputable section
namespace BoundaryDomains.Plateau

open Matrix Finset Filter Topology Real
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {E : V → V → Prop} {i : Aggregation}
  {d n l : ℕ} {P : Table V d} {Q : Table V n} {x z q δ a b t : ℝ}

def SlopeOrders (G : SimpleGraph V) (q : ℝ) : Prop :=
  ∃ E : V → V → Prop, (∀ u v, G.Adj u v ↔ E u v ∨ E v u) ∧
    (∀ u v, E u v → ¬ E v u) ∧ (edges E).card = G.edgeFinset.card ∧
    ∀ (i : Aggregation) (γ : ℝ), 0 < γ → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in 𝓝[>] 0, ∃ (d : ℕ) (P : Table V d),
        0 < d ∧ log (d:ℝ) ≤ C * Phase.rate x ∧ (∀ v, IsProjection (P v)) ∧
          expense i E P ≤ x ∧ value i E x - γ*x ≤ score P ∧
          q + (slope i E q - γ)*x ≤ score P

end BoundaryDomains.Plateau

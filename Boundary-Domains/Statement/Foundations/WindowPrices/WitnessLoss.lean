import Statement.Foundations.Experiments.ResidualData

/-! # Two optimality deficits for the same table and the free unitary cost -/

noncomputable section
namespace BoundaryDomains.Pricing

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop} {d : ℕ}

def deficit (E : V → V → Prop) (P : Table V d) (z : ℝ) : ℝ :=
  optimum .complex E d z - (score P - (violations E P z : ℝ) / d)

def priceAt (E : V → V → Prop) (d : ℕ) (z : ℝ) : ℝ :=
  sInf (Residual.prices .complex E true d z)

end BoundaryDomains.Pricing

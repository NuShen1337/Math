import Statement.Inverse.PhaseRates.RateData
import Statement.Foundations.Experiments.Definitions

/-! # The inverse error scale for a physical dimension budget -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

def logRadius (c : ℝ) (D : ℕ) : ℝ :=
  c * (log (D:ℝ) * log (log (D:ℝ))) ^ (1/3:ℝ)

def budgetWindow (c : ℝ) (D : ℕ) : ℝ :=
  exp (-(logRadius c D))

def leastOrder (F : Coeff) (E : V → V → Prop) (q z : ℝ) :=
  (cost F E z q).toNat

end BoundaryDomains.Phase

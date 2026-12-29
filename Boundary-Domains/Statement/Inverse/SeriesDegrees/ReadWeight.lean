import Statement.Inverse.SeriesGraph.OneSeries

/-! # Rational coefficients for graph payments -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Controller Finset

def coefficient (ρ : ℚ) (T : ℕ → ℕ) (L : ℕ → Graph) (i : ℕ) : ℚ :=
  ρ^(T i) / ((2:ℚ)^(T i+1)*(L i).n)

def fixedPart (m : ℕ) (ρ : ℚ) : ℚ := (m:ℚ)-2-1/(2-ρ)

def graphSize (G : Graph) : ℝ := (G.n:ℝ)

def unused (u : Graph → ℝ) (G : Graph) : ℝ := graphSize G - u G

end BoundaryDomains.Effective

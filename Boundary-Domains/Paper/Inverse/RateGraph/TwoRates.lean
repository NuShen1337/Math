import Paper.Inverse.RateGraph.RatesExist

/-! # Power and logarithmic costs for the same strict law -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {V J W : Type}

variable {G : SimpleGraph V} {A : SimpleGraph W} [Fintype V] [Fintype W]
  {u : Bool} {q l : ℕ} {K ρ B δ : ℝ}

open Factor

theorem two_rates (siegel : SiegelFourSquares) {s : ℚ} (hs : 0 < s) (g : ℕ) :
    (∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (Q : ℕ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ g ≤ A.girth ∧
        Law A Q (fun z => (1/z)^(s:ℝ))) ∧
    (∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (Q : ℕ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ g ≤ A.girth ∧
        Law A Q (fun z => (Real.log (1/z))^(s:ℝ))) :=
  ⟨power_graph siegel false hs g,power_graph siegel true hs g⟩

end BoundaryDomains.Rates

import Statement.Inverse.DiagramInput.GraphJob
import Statement.Inverse.Timetable.PricingData
import Statement.Inverse.Construction.Definitions

/-! # One weight sequence shared by the three readings -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

def paymentWeight (ρ : ℚ) (T : ℕ → ℕ) (L : ℕ → Effective.Graph) (i : ℕ) : ℝ :=
  (ρ:ℝ)^(T i)/((2:ℝ)^(T i+1)*(L i).n)

def onSeries (m : ℕ) (ρ : ℚ) (T : ℕ → ℕ) (L : ℕ → Effective.Graph)
    (χ : Effective.Graph → ℝ) : ℝ :=
  m-2-1/(2-(ρ:ℝ)) + ∑' i, paymentWeight ρ T L i * χ (L i)

def strictRead (F : Coeff) (G : Effective.Graph) := strict F G.G.Adj

structure OneSeries [Fintype V] (U : SimpleGraph V) (m : ℕ) (ρ : ℚ)
    (T : ℕ → ℕ) (L : ℕ → Effective.Graph) : Prop where
  positive : 0 < ρ
  small : ρ < 1
  dates : StrictMono T
  size : ∀ i, 0 < (L i).n
  exactValue : Readings U (onSeries m ρ T L (strictRead .rational))
    (onSeries m ρ T L Effective.Graph.A) (onSeries m ρ T L Effective.Graph.a)
  tail : ∀ χ : Effective.Graph → ℝ, (∀ i, 0 ≤ χ (L i) ∧ χ (L i) ≤ (L i).n) →
    ∀ n k : ℕ, k ≤ T n → (∑' j, paymentWeight ρ T L (j+n) * χ (L (j+n))) ≤ (1/2:ℝ)^k

end BoundaryDomains.Controller

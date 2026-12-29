import Statement.Foundations.Chains.Systems
import Statement.Foundations.Alternation.GameTable

/-! # Alternation at the two endpoints and the largest fiber size -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {d n L : ℕ} {z t : ℝ} {F : Coeff} {A B P Q : Square d}

def projectedAlt [LinearOrder V] [Fintype V] (F : Coeff) (R : Signs V)
    (g : Word V → Bool) : ℝ :=
  2 * strict F (conflict R g).Adj + delta g

def approximateAlt [LinearOrder V] [Fintype V] (F : Coeff) (R : Signs V)
    (g : Word V → Bool) : ℝ :=
  2 * soft F (conflict R g).Adj + delta g

def maxFiber [Fintype V] [Fintype W] (f : V → W) : ℕ :=
  univ.sup fun i => (fiber f i).card

end BoundaryDomains.Flips

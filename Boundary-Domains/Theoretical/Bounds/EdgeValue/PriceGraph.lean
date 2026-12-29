import Theoretical.Bounds.EdgeValue.LocalHeight
import Theoretical.Bounds.EdgeValue.MeasuredField

/-! # Pointwise estimates on the full configuration space -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

variable [Fintype V] {T : Table (Board G b k n) d} {H : Tariff G b k n}

theorem Priced.consequences (hh : Priced F G b k n t p H) (hp : p.Prime)
    (hv : Valid F G b k n t p T) :
    rankValue (reading G b k n t T) ≤ adjusted (mass (reading G b k n t T)) (H d T) ∧
    adjusted (mass (reading G b k n t T)) (H d T) ≤ mass (reading G b k n t T) + H d T := by
  exact adjusted_bounds (measured_positive hv.measured) hv.2.1 hp (hh _ T hv).1

theorem Priced.line (hh : Priced F G b k n t p H) (hp : p.Prime)
    (hv : Valid F G b k n t p T) (u : ℝ) :
    (1+u)*rankValue (reading G b k n t T) ≤ H d T + Real.exp u*mass (reading G b k n t T) := by
  exact priced_support (measured_positive hv.measured) hv.2.1 hp (hh _ T hv).1 u

end BoundaryDomains.Bounds.Capacity

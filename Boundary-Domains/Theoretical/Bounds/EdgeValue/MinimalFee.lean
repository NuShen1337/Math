import Statement.Bounds.EdgeValue.MarketData
import Theoretical.Bounds.EdgeValue.MeasuredField
import Theoretical.Bounds.EdgeCapacity.CornerSetup

/-! # There are admissible prices simultaneously at all capacities -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem schedule_exists [Fintype V] (F : Coeff) (G : V → V → Prop) (p : ℕ) :
    Nonempty (Schedule F G p) := by
  choose n t hs using choose_setup G
  exact ⟨⟨n,t,fun b k _ _ => hs b k,fun b k => naturalFee G b k (n b k) (t b k) p,
    fun _ _ _ _ => natural_priced _ _ _ _ _ _ _⟩⟩

end BoundaryDomains.Bounds.Capacity

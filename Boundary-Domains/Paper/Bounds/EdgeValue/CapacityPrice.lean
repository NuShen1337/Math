import Theoretical.Bounds.EdgeValue.SupremumTarget
import Theoretical.Bounds.EdgeValue.MinimalFee
import Paper.Bounds.EdgeValue.PriceComparison
import Paper.Bounds.EndpointTest.TraceComparison

/-! # Reading a single term in the supremum from a rational capacity -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

variable [Fintype V]

theorem Schedule.included_iff [Nonempty V] (S : Schedule F G p) (hp : p.Prime)
    (hb : 0 < b) (hk : 0 < k) :
    Included S b k ↔ (k:ℝ)/b ≤ soft .complex G := by
  have he := trace_comparison (S.setup b k hb hk) hb hk hp F
  exact ⟨fun h => he.mp h.2.2,fun h => ⟨hb,hk,he.mpr h⟩⟩

theorem Schedule.term (S : Schedule F G p) (hp : p.Prime) (hb : 0 < b) (hk : 0 < k) :
    (k:ℝ)/b * (S.length b k + 2 : ℝ) *
      sInf (amounts F G b k (S.pad b k) (S.length b k) p (S.rate b k) adjusted) =
        max 0 ((k:ℝ)/b - strict F G) := by
  rw [(price_comparison (S.setup b k hb hk) hb hk hp (S.priced b k hb hk)).1]
  exact scaled_target F G hb hk _

end BoundaryDomains.Bounds.Capacity

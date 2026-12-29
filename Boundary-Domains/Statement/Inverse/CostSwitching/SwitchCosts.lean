import Statement.Inverse.Realization.JointData
import Statement.Inverse.Switches.SwitchData

/-! # Costs and positive windows without a prescribed rate at zero -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

/-- Four identical tests on a single unitary. The unitary does not occur in
the computation program. -/
def fourQuartics (_ : Fin 4) : Expr Unit := quarticTest (.var ())

/-- The two strict costs may be arbitrary real infima. Only the positive
window has a quantitative witness bound. -/
structure CostLayer (L : Curve) (G : SimpleGraph V) (q : ℕ) (u v : ℝ) : Prop where
  rat : strict .rational G.Adj = q-u-v
  analytic : strict .complex G.Adj = q-v
  cap : ∀ᶠ z : ℝ in 𝓝[>] 0, envelope .complex G.Adj z ≤ q
  upper : UpperWindow L G q

end BoundaryDomains.Joint

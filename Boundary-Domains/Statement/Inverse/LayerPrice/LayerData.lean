import Statement.Inverse.LayerPrice.BoxData
import Statement.Inverse.Discount.PriceData

/-! # A projection and a commutator that pay for a given matrix -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

structure Receipt (F : Coeff) (A : Square d) (P X Y : Square d) : Prop where
  proj : IsProjection P
  field : Entries F P
  first : InBox F X
  second : InBox F Y
  exactCost : A-P=X*Y-Y*X

def CanPay (F : Coeff) (A : Square d) : Prop :=
  ∃ P X Y, Receipt F A P X Y

end BoundaryDomains.Controller

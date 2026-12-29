import Statement.Inverse.Discount.DiscountData

/-! # Converting the missing trace into a rank and one commutator -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

def missing (H A : R) := star (H*(1-A)) * (H*(1-A))

def bill (H A P X Y : R) := missing H A - P - (X*Y-Y*X)

def ledger (D : Scale R) (H A P X Y : R) :=
  2 + D.rk P + 40*D.rk (bill H A P X Y)

end BoundaryDomains.Controller

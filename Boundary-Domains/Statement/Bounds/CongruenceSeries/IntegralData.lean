import Statement.Bounds.EdgeCapacity.CornerData
import Statement.Bounds.Letters.MomentData

/-! # Divisibility of complex entries lying in the real localization -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

def ModZero (p k : ℕ) (M : Square s) : Prop :=
  ∀ i j, ∃ a : ℝ, multiple p k a ∧ M i j = a

def embedReal (A : Mat s) : Square s := A.map Complex.ofReal

def signs (f : Letter V b k → Mat s) : Table (Letter V b k) s :=
  fun i => if i.2.2 then -embedReal (f i) else embedReal (f i)

end BoundaryDomains.Bounds.Capacity

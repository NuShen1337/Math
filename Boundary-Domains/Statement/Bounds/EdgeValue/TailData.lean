import Statement.Bounds.EndpointTest.EdgeCosts
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # The signed characteristic coefficient and the localized determinant charge -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

def tailValue (P : Square d) : ℂ :=
  (-1 : ℂ)^P.rank * P.charpoly.coeff (d-P.rank)

def charge (p d : ℕ) (q : ℚ) : ℝ :=
  Real.log p / d * max 0 (-(padicValRat p q : ℝ))

def determinantFee (p : ℕ) (P : Square d) : ℝ :=
  sInf {h | ∃ q : ℚ, tailValue P = q ∧ h = charge p d q}

def quotes (c h : ℝ) : Set ℝ :=
  {x | ∃ u : ℝ, 0 ≤ u ∧ x = (h+Real.exp u*c)/(1+u)}

def adjusted (c h : ℝ) : ℝ := sInf (quotes c h)

end BoundaryDomains.Bounds.Capacity

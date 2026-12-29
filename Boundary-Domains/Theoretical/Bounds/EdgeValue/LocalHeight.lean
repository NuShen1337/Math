import Theoretical.Bounds.EdgeValue.CostDual
import Theoretical.Bounds.EdgeValue.SelectedSum
import Theoretical.Bounds.EdgeValue.RationalTail

/-! # The arithmetic charge controls every supporting line -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem priced_support (ht : P.PosSemidef) (hl : localized p P)
    (hp : p.Prime) (hh : determinantFee p P ≤ h) (u : ℝ) :
    (1+u)*rankValue P ≤ h + Real.exp u*mass P := by
  obtain ⟨_,_,_,_,he⟩ := local_amount hp hl (tail_positive ht)
  exact (normalized_exponential u ht).trans (add_le_add_left (he.trans hh) _)

theorem adjusted_bounds (ht : P.PosSemidef) (hl : localized p P) (hp : p.Prime)
    (hh : determinantFee p P ≤ h) :
    rankValue P ≤ adjusted (mass P) h ∧ adjusted (mass P) h ≤ mass P+h := by
  exact dual_le fun u _ => priced_support ht hl hp hh u

theorem required_fee (ht : P.PosSemidef) (hl : localized p P) (hp : p.Prime)
    (hh : determinantFee p P ≤ h) (hx : x ≤ rankValue P) (hc : 0 < mass P)
    (hcx : mass P ≤ x) : x*Real.log (x/mass P) ≤ h := by
  have h0 := hc.trans_le hcx
  have hu := Real.log_nonneg ((one_le_div hc).mpr hcx)
  apply invoice_log hc h0
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (priced_support ht hl hp hh _)

end BoundaryDomains.Bounds.Capacity

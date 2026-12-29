import Theoretical.Bounds.EdgeValue.LocalTail
import Theoretical.Bounds.EdgeValue.PrimeEstimate

/-! # A canonical fee and its exact logarithmic estimate -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem local_amount (hp : p.Prime) (hl : localized p P) (ht : 0 < (tailValue P).re) :
    ∃ q : ℚ, 0 < q ∧ tailValue P = q ∧ determinantFee p P = charge p d q ∧
      -Real.log (tailValue P).re / d ≤ determinantFee p P := by
  obtain ⟨x,hx,he⟩ := tail_local hl
  rw [he,Complex.ofReal_re] at ht
  obtain ⟨n,k,hn,hq⟩ := positive_fraction hp ht hx
  have hh := hp.pos
  have hu : tailValue P = (((n:ℚ)/p^k : ℚ) : ℂ) := by rw [he,hq]; push_cast; rfl
  refine ⟨_,by positivity,hu,charge_unique hu p,?_⟩
  rw [charge_unique hu p,he,Complex.ofReal_re,hq]
  exact prime_charge hp hn k d

theorem nonnegative_fee (hp : p.Prime) (hl : localized p P) (ht : 0 < (tailValue P).re) :
    0 ≤ determinantFee p P := by
  obtain ⟨q,_,_,he,_⟩ := local_amount hp hl ht
  rw [he,charge]
  exact mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (by positivity)) (le_max_left _ _)

end BoundaryDomains.Bounds.Capacity

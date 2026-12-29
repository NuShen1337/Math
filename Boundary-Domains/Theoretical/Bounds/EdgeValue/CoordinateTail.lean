import Theoretical.Bounds.EdgeValue.PositiveFactors
import Theoretical.Bounds.EdgeValue.LocalTail
import Theoretical.Bounds.Placement.FieldMask
import Theoretical.Foundations.Costs.SupportCut

/-! # A coordinate compression has pseudodeterminant one -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem projection_tail (h : IsProjection P) : tailValue P = 1 := by
  have hh := h.positive.isHermitian
  rw [principal_product hh, show (∏ i ∈ univ.filter (fun i => hh.eigenvalues i ≠ 0),
      hh.eigenvalues i) = 1 from ?_,Complex.ofReal_one]
  refine prod_eq_one fun i hi => ?_
  have he : IsIdempotentElem P := h.idem
  have hu := he.spectrum_subset ℝ (hh.eigenvalues_mem_spectrum_real i)
  exact (show hh.eigenvalues i = 0 ∨ hh.eigenvalues i = 1 from hu).resolve_left (mem_filter.mp hi).2

theorem coordinate_free (p : ℕ) (h : coordinate P) : determinantFee p P = 0 := by
  have ht : tailValue P = ((1:ℚ):ℂ) := by rw [projection_tail (coordinate_projection h),Rat.cast_one]
  rw [charge_unique ht p]
  simp [charge]

end BoundaryDomains.Bounds.Capacity

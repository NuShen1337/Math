import Statement.Bounds.EndpointTest.EdgeCosts
import Theoretical.Foundations.Corners.ResidualVertex
import Theoretical.Bounds.ColumnPlacement.CutMask
import Theoretical.Bounds.ColumnPlacement.ErrorMass

/-! # Trace of the uncovered coordinate summand -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem hs_copies (k : ℕ) (M : Square s) : hsSquare (k • M) = (k : ℝ)^2 * hsSquare M := by
  rw [hsSquare,hsSquare,← Nat.cast_smul_eq_nsmul ℂ,conjTranspose_smul,star_natCast,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    ← Complex.ofReal_natCast,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  ring

theorem missing_rank (hs : 0 < s) (T : Finset (Fin s)) :
    ((1-mask T).rank : ℝ)/s = 1 - ((mask T).rank : ℝ)/s := by
  have h : ((mask T).rank : ℝ) + (1-mask T).rank = s := by
    exact_mod_cast Residual.complement_rank (mask_proj T)
  rw [eq_sub_iff_add_eq,← add_div,add_comm,h,div_self (by positivity)]

theorem order_norm (hm : 0 ≤ M) (hx : 0 ≤ x) (he : M ≤ x • (1 : Square s)) :
    ‖M‖ ≤ x := by
  rw [← Algebra.algebraMap_eq_smul_one] at he
  exact (CStarAlgebra.norm_le_iff_le_algebraMap _ hx hm).mpr he

end BoundaryDomains.Bounds.Capacity

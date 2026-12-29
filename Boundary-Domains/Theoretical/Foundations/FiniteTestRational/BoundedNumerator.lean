import Theoretical.Foundations.FiniteTestRational.ScaleHermitian
import Theoretical.Foundations.Tables.Compactness

/-! # Every real and imaginary numerator lies in the search box -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem coordinate_norm (M : Square d) (i j : Fin d) : ‖M i j‖ ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (PiLp.single 2 j 1)
  rw [PiLp.norm_single,norm_one,mul_one,PiLp.ofLp_single,Matrix.mulVec_single_one] at h
  exact (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin d) ℂ).symm (M.col j)) i).trans h

theorem numerators_boxed {b : ℕ} (U : V → IntBlock d) (hb : 0 < b)
    (h : ∀ v, IsProjection (unpack b (U v))) : Boxed b U := by
  intro v i j
  have hu : ‖(U v i j:ℂ)‖ ≤ (b:ℝ) := by
    change ‖scalarMap (U v) i j‖ ≤ _
    rw [scalar_unpack _ hb]
    refine (coordinate_norm _ i j).trans ?_
    rw [norm_smul,Complex.norm_natCast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg b) (h v).norm_le_one
  have hr := (Complex.abs_re_le_norm _).trans hu
  have hi := (Complex.abs_im_le_norm _).trans hu
  rw [← GaussianInt.intCast_re] at hr
  rw [← GaussianInt.intCast_im] at hi
  exact_mod_cast And.intro hr hi

end BoundaryDomains.FiniteTest

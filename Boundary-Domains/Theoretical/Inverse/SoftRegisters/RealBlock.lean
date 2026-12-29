import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Theoretical.Inverse.Forms.FormBasis
import Theoretical.Inverse.SoftReward.FractionCap
import Theoretical.Inverse.RateClock.LadderBound
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Two positive rational Gram forms for one rejected pair -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

open scoped MatrixOrder

theorem gram_gap (A : Square d) (h : ‖A‖ < t) : (t^2 • (1:Square d) - Aᴴ*A).PosDef := by
  have h₁ := CStarAlgebra.star_mul_le_algebraMap_norm_sq A
  rw [star_eq_conjTranspose,Algebra.algebraMap_eq_smul_one] at h₁
  have h₂ : 0 < t^2-‖A‖^2 := by nlinarith [norm_nonneg A]
  have h₃ := ((show (1:Square d).PosDef from PosDef.one).smul h₂).add_posSemidef
    (sub_nonneg.mpr h₁).posSemidef
  rwa [sub_smul,← add_sub_assoc,sub_add_cancel] at h₃

theorem gram_other (A : Square d) (h : t^2 < 1) :
    (1-(t^2 • (1:Square d)-Aᴴ*A)).PosDef := by
  have h₁ := ((show (1:Square d).PosDef from PosDef.one).smul (sub_pos.mpr h)).add_posSemidef
    (posSemidef_conjTranspose_mul_self A)
  rw [sub_smul,one_smul] at h₁
  rwa [sub_sub_eq_add_sub,add_sub_right_comm]

theorem gram_entries (ha : Entries .rational A) (a : ℚ) :
    Entries .rational ((a:ℝ)^2 • (1:Square d) - Aᴴ*A) := by
  refine Entries.sub ?_ (ha.star.mul ha)
  rw [← Complex.coe_smul]
  exact (Entries.one _).smul (by
    rw [Complex.ofReal_pow,Complex.ofReal_ratCast,pow_two]
    exact Coeff.mul (Coeff.rational_scalar _ _) (Coeff.rational_scalar _ _))

end BoundaryDomains.Payment

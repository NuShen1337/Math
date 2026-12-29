import Theoretical.Inverse.Repair.PartialPolar
import Theoretical.Inverse.Repair.GramColumns

/-! # Every recovered subspace lies in the original physical space -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {P : Table Axis d} {V₀ : Forms.Frame (11*d)} {B : Square (11*d)}

theorem first_covers (d : ℕ) : firstSpace d * standard d 0 = standard d 0 := by
  rw [firstSpace,spaces,plane,Matrix.mul_assoc,(standard_orthogonal d).iso,Matrix.mul_one]

theorem no_leak (h : Fits F (fun i j : Axis => i ≠ j) z P) (hz : 10*z < 1)
    (hu : V₀.val * B = synth P) (hb : B * B = (synth P)ᴴ * synth P) (i : Axis) :
    standard d 0 * backed P V₀ i = V₀.val * liftAxis P i := by
  have he : (1 - firstSpace d) * synth P = 0 := by
    rw [synth,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,first_covers,
      sub_self,Matrix.zero_mul]
  have hl : ((1 - firstSpace d)*V₀.val) * ((synth P)ᴴ * synth P) = 0 := by
    rw [← hb,Matrix.mul_assoc,← Matrix.mul_assoc V₀.val,hu,← Matrix.mul_assoc,he,Matrix.zero_mul]
  have ht := annihilate h hz _ hl i
  rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at ht
  rw [backed,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact (Matrix.mul_assoc _ _ _).trans ht.symm

theorem gram_preserved (ha : Aᴴ * A = 1) (X : Block ℂ m n) (Y : Block ℂ m k) :
    (A * X)ᴴ * (A * Y) = Xᴴ * Y := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,ha,Matrix.one_mul]

theorem backed_gram (hp : ∀ i, IsProjection (P i))
    (hu : ∀ i, standard d 0 * backed P V₀ i = V₀.val * liftAxis P i) (i j : Axis) :
    (backed P V₀ i)ᴴ * backed P V₀ j = if i = j then P i else 0 := by
  have hv : V₀.valᴴ * V₀.val = 1 := V₀.property.1
  rw [← gram_preserved ((standard_orthogonal d).iso 0),hu,hu,gram_preserved hv,lift_gram hp]

theorem backed_support (hp : ∀ i, IsProjection (P i)) (i : Axis) :
    backed P V₀ i * P i = backed P V₀ i := by
  rw [backed,Matrix.mul_assoc _ (liftAxis P i),lift_support hp]

end BoundaryDomains.Compiler

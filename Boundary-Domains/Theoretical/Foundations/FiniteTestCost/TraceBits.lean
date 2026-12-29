import Theoretical.Foundations.FiniteTestCost.InputBits
import Theoretical.Foundations.FiniteTestCost.VerifyLimit

/-! # Signed coordinate lengths of every integral gate output -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r : ℝ} {b p q : ℕ} {U : Fin n → IntBlock d} {t : ℚ}

theorem power_bits {x : GaussianInt} {L : ℕ} (h : ‖(x:ℂ)‖ ≤ 2^L) :
    |x.re| ≤ (2:ℤ)^L ∧ |x.im| ≤ (2:ℤ)^L := by
  have ha := (Complex.abs_re_le_norm _).trans h
  have hb := (Complex.abs_im_le_norm _).trans h
  rw [← GaussianInt.intCast_re] at ha
  rw [← GaussianInt.intCast_im] at hb
  exact_mod_cast And.intro ha hb

theorem bit_budget (real : Bool) (E : Fin n → Fin n → Prop) {L : ℕ}
    (h : Digits L b p q t U) :
    (verify real E b p q t U).cost ≤ verifierCount n d ∧
      ∀ z ∈ (verify real E b p q t U).values,
        |z.re| ≤ (2:ℤ)^bitBound d L ∧ |z.im| ≤ (2:ℤ)^bitBound d L := by
  have hm := full_budget real E (digits_height h)
  refine ⟨hm.1,fun z hz => power_bits ?_⟩
  rw [bitBound,pow_mul]
  exact hm.2 z hz

end BoundaryDomains.FiniteVerify

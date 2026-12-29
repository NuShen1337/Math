import Theoretical.Foundations.FiniteDecision.RealEven
import Theoretical.Foundations.FiniteDecision.LiftScalar
import Theoretical.Foundations.Coefficients.Realification
import Theoretical.Foundations.Tables.Endpoints
import Paper.Foundations.FiniteDecision.InvSound

/-! # From an order-eleven witness to real and limiting tests -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [Fintype W] {H : SimpleGraph W}

theorem order_real (h : t ≤ optimum .complex H.Adj 11 0) :
    t ≤ optimum .real H.Adj 22 0 := by
  obtain ⟨P,hp,he⟩ := optimum_attained .complex H.Adj 11 (le_refl 0)
  exact (h.trans_eq he.symm).trans ((realify_score hp).symm.trans_le hp.realify.le_optimum)

theorem real_le_complex (d : ℕ) :
    optimum .real H.Adj d 0 ≤ optimum .complex H.Adj d 0 := by
  obtain ⟨P,hp,he⟩ := optimum_attained .real H.Adj d (le_refl 0)
  have hc : Fits .complex H.Adj 0 P := ⟨hp.proj,fun _ _ _ => trivial,hp.edge⟩
  exact he.symm.trans_le hc.le_optimum

theorem strict_at_most_soft (hd : 0 < d) :
    optimum .complex H.Adj d 0 ≤ soft .complex H.Adj :=
  (BoundaryDomains.optimum_le_envelope .complex H.Adj hd le_rfl).trans (strict_le_soft _ _)

end BoundaryDomains.FiniteTest

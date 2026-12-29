import Theoretical.Foundations.FiniteTestCost.TraceBits
import Theoretical.Foundations.FiniteTestCost.OperationBound
import Theoretical.Foundations.FiniteTestCost.ProductBits
import Paper.Foundations.FiniteTestCost.IntegerSound

/-! # Polynomial-time verification by integral arithmetic on explicitly supplied tables -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem polynomial_verifier {b p q L : ℕ} {t : ℚ} {U : Fin n → IntBlock d}
    (real : Bool) (E : Fin n → Fin n → Prop) (h : Digits L b p q t U)
    (hd : 0 < d) (hb : 0 < b) (hq : 0 < q) :
    let V := verify real E b p q t U
    (V.result = true ↔ Fits (subfield real) E ((p:ℝ)/q) (rationalTable b U) ∧
        (t:ℝ) ≤ score (rationalTable b U)) ∧
    V.cost ≤ n^2 * (2*d^5+6*d^4+6*d^3+8*d^2+3*d+5) +
      n * (2*d^3+9*d^2+7*d+10) + 9 ∧
    ∀ z ∈ V.values,
      |z.re| ≤ (2:ℤ)^((L+1)*((d+1)*13)) ∧
      |z.im| ≤ (2:ℤ)^((L+1)*((d+1)*13)) := by
  obtain ⟨hc,hs⟩ := bit_budget real E h
  exact ⟨program_iff real E b p q t U hd hb hq,hc.trans_eq (count_eq n d),hs⟩

end BoundaryDomains.FiniteVerify

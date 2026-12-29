import Theoretical.Bounds.Panel.FirstFour
import Theoretical.Bounds.Panel.FrontPair

/-! # Rank and support of the residual projection of two axes -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

theorem remainder (hp : IsProjection P) (hq : IsProjection Q) (ho : P*Q = 0) :
    IsProjection (1-(P+Q)) ∧ P*(1-(P+Q)) = 0 ∧ Q*(1-(P+Q)) = 0 ∧
    P.rank + Q.rank + (1-(P+Q)).rank = d := by
  have hr := zero_rev hp hq ho
  have h : IsProjection (P+Q) :=
    ⟨by rw [conjTranspose_add,hp.hermitian,hq.hermitian],
      by simp [add_mul,mul_add,ho,hr,hp.idem,hq.idem]⟩
  have he : (P+Q).rank = P.rank + Q.rank := by
    apply Nat.cast_injective (R := ℂ)
    rw [← h.trace_eq_rank,trace_add,Nat.cast_add,hp.trace_eq_rank,hq.trace_eq_rank]
  refine ⟨Residual.complement h,?_,?_,by rw [← he];exact Residual.complement_rank h⟩
  · simp [mul_sub,mul_add,hp.idem,ho]
  · simp [mul_sub,mul_add,hq.idem,hr]

end BoundaryDomains.Bounds.Panels

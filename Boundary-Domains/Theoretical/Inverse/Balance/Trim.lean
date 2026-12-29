import Theoretical.Inverse.Axes.AxisFrame
import Theoretical.Foundations.Reader.AxisBases

/-! # Subprojections of any prescribed rank -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {P Q : Square d}

theorem take_rank (hp : IsProjection P) (h : m ≤ P.rank) :
    ∃ Q : Square d, IsProjection Q ∧ P*Q = Q ∧ Q.rank = m := by
  obtain ⟨A,ha,he⟩ := hp.basis
  let f : Fin m → Fin P.rank := Fin.castLE h
  let B := A.submatrix id f
  have hf : Function.Injective f := fun i j hij => Fin.ext (congrArg (fun i : Fin P.rank => i.val) hij)
  have hb : Bᴴ*B = 1 := by
    ext i j
    have hi := congrArg (fun X => X (f i) (f j)) ha
    change (Aᴴ*A) (f i) (f j) = (1 : Square m) i j
    simpa only [Matrix.one_apply,hf.eq_iff] using hi
  have hf' : P*A=A := by
    exact (congrArg (fun X : Square d => X * A) he.symm).trans
      (by rw [Matrix.mul_assoc,ha,Matrix.mul_one])
  have ht : P*B=B := by
    ext i j
    exact congrArg (fun X => X i (f j)) hf'
  exact ⟨_,plane_proj hb,by rw [plane,← Matrix.mul_assoc,ht],plane_rank hb⟩

theorem remove_rank (hp : IsProjection P) (hq : IsProjection Q) (h : P*Q = Q) :
    (P-Q).rank + Q.rank = P.rank := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add,← (hp.diff hq h).trace_eq_rank,← hq.trace_eq_rank,
    ← hp.trace_eq_rank,trace_sub,sub_add_cancel]

theorem reverse_zero (hp : IsProjection P) (hq : IsProjection Q) (h : P*Q = 0) : Q*P = 0 := by
  have hv := congrArg Matrix.conjTranspose h
  rwa [conjTranspose_mul,hp.hermitian,hq.hermitian,conjTranspose_zero] at hv

theorem combine_rank (hp : IsProjection P) (hq : IsProjection Q) (h : P*Q = 0) :
    IsProjection (P+Q) ∧ (P+Q).rank = P.rank + Q.rank := by
  have hr : IsProjection (P+Q) := by
    constructor
    · rw [conjTranspose_add,hp.hermitian,hq.hermitian]
    · rw [add_mul,mul_add,mul_add,hp.idem,hq.idem,h,reverse_zero hp hq h,add_zero,zero_add]
  refine ⟨hr,?_⟩
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add,← hr.trace_eq_rank,← hp.trace_eq_rank,← hq.trace_eq_rank,trace_add]

end BoundaryDomains.Compiler

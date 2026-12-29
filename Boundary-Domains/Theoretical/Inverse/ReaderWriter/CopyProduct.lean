import Theoretical.Inverse.ReaderWriter.BlockExpansion

/-! # Multiplication of scalar matrices in a corner -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable [Algebra ℂ R] {V : Quad R}

omit [Algebra ℂ R] in
theorem Four.unit_prod (h : Four P V) (i j k l : Answer) :
    V i * star (V j) * (V k * star (V l)) =
    if j=k then V i * star (V l) else 0 := by
  rw [← mul_assoc,mul_assoc (V i),h.gram]
  split
  · rw [h.right]
  · rw [mul_zero,zero_mul]

theorem Four.column (h : Four P V) (M : Square 4) (k l : Answer) :
    liftBlock V M * (V k * star (V l)) =
    ∑ i, M (index4 i) (index4 k) • (V i * star (V l)) := by
  simp only [liftBlock,sum_mul,smul_mul_assoc,h.unit_prod]
  simp [smul_ite]

theorem Four.product (h : Four P V) (M N : Square 4) :
    liftBlock V (M*N) = liftBlock V M * liftBlock V N := by
  conv_rhs => rhs; unfold liftBlock
  simp only [mul_sum,mul_smul_comm,h.column,Finset.smul_sum,smul_smul]
  unfold liftBlock
  rw [sum_comm (f:=fun k l => ∑ i, _)]
  conv_rhs => arg 2; ext l; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,← Equiv.sum_comp index4,Finset.sum_smul]
  exact sum_congr rfl fun a _ => by rw [mul_comm]

end BoundaryDomains.Free

import Theoretical.Foundations.FiniteTestCost.VertexOutput

/-! # Cross-multiplying the score comparison with a positive denominator -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem sum_real (f : Fin n → GaussianInt) :
    (∑ i, f i).re = ∑ i, (f i).re := by
  let e : GaussianInt →+ ℤ := ⟨⟨fun z => z.re,rfl⟩,fun _ _ => rfl⟩
  exact map_sum e f univ

theorem compare_fraction (b d : ℕ) (t : ℚ) (r : ℤ) :
    t.num*d*b ≤ (t.den:ℤ)*r ↔ t*d*b ≤ (r:ℚ) := by
  have h : 0 < (t.den:ℚ) := by exact_mod_cast t.den_pos
  rw [← Int.cast_le (R := ℚ)]
  push_cast
  rw [← Rat.mul_den_eq_num]
  conv_rhs => rw [← mul_le_mul_iff_right₀ h]
  ring_nf

theorem value_score (b : ℕ) (t : ℚ) (U : Fin n → IntBlock d) :
    (total b t U).result = true ↔ t*d*b ≤ ∑ i, (((U i).trace.re : ℤ) : ℚ) := by
  simp only [total,Trace.next,wires,value_total,value_addAll,bit,store,
    decide_eq_true_eq,Zsqrtd.re_mul,Zsqrtd.re_natCast,Zsqrtd.im_natCast,
    Zsqrtd.re_intCast,Zsqrtd.im_intCast,mul_zero,zero_mul,add_zero,sum_real]
  rw [compare_fraction]
  simp

end BoundaryDomains.FiniteVerify

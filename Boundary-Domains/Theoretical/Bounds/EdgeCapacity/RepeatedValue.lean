import Statement.Bounds.EdgeCapacity.CornerData
import Theoretical.Inverse.Forms.CommonGram
import Theoretical.Inverse.Orders.RationalMix
import Theoretical.Inverse.FieldList.FieldAverage

/-! # The two measured quantities are invariant under a common repetition -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem rank_repeat (P : Square d) (n : ℕ) : (amplify n P).rank = P.rank*n := by
  rw [← Factor.repeat_eq,Factor.repeat_rank]

theorem rank_value_repeat (P : Square d) (hn : 0 < n) : rankValue (amplify n P) = rankValue P := by
  rw [rankValue,rankValue,rank_repeat,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ (by positivity)

theorem mass_repeat (P : Square d) (hn : 0 < n) : mass (amplify n P) = mass P := by
  rw [mass,mass,Plateau.amplify_trace,Nat.cast_mul,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,mul_zero,sub_zero]
  exact mul_div_mul_right _ _ (by positivity)

theorem compress_repeat (t k n : ℕ) (P Q : Square d) :
    amplify n (compress t k P Q) = compress t k (amplify n P) (amplify n Q) := by
  rw [compress,Short.repeat_scalar_mul,amplify_mul,amplify_mul,compress]

end BoundaryDomains.Bounds.Capacity

import Theoretical.Bounds.CongruenceSeries.RealBlock

/-! # Even repetition removes the orientation obstruction -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem det_power (n : ℕ) (M : Square s) : (amplify n M).det = M.det ^ n := by
  rw [← Factor.repeat_eq, Factor.repeatMap, Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  simp

theorem unit_det_squared (hm : Entries .real M) (hu : M ∈ unitary (Square s)) :
    M.det ^ 2 = 1 := by
  have h := congrArg Matrix.det (real_orthogonal hm hu)
  rw [det_mul, det_transpose,det_one] at h
  rw [← real_det hm,sq,← Complex.ofReal_mul,h,Complex.ofReal_one]

theorem six_det (hm : Entries .real M) (hu : M ∈ unitary (Square s)) :
    (amplify 6 M).det = 1 := by
  rw [det_power, show 6=2*3 by rfl,pow_mul,unit_det_squared hm hu,one_pow]

end BoundaryDomains.Bounds.Capacity

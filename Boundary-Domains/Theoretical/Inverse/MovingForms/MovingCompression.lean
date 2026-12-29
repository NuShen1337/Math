import Theoretical.Inverse.MovingForms.MovingEnergy
import Theoretical.Inverse.MovingForms.MovingResidual

/-! # Compressing the tangent estimate onto an eigenspace -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem remainder_bound {S T W : Square d} {k : ℝ} (hk : 0 ≤ k)
    (hp : IsProjection P) (hh : ‖H‖ ≤ 1)
    (hs : star S = S) (ht : star T = T)
    (he : T*P = -(L.b • (S*H*(S*P)))) (hw : S*W*S ≤ k • (1 : Square d)) :
    P*(T*W*T)*P ≤ (L.b^2*k*‖S*P‖^2) • (1 : Square d) := by
  have hz := energy_bound (B:=H*(S*P)) hk hw
  have hm : ‖H*(S*P)‖ ≤ ‖S*P‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hh)
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2) hk
  rw [L.residual_energy hp hs ht he,mul_assoc (L.b^2),mul_smul]
  exact smul_le_smul_of_nonneg_left
    (hz.trans (smul_le_smul_of_nonneg_right hu (show (0 : Square d) ≤ 1 from zero_le_one))) (sq_nonneg _)

theorem drop_linear {S T W : Square d} {u : ℝ} (hu : 0 ≤ u)
    (hp : IsProjection P) (h : P*T*P ≤ 0)
    (hv : S-r • (1 : Square d) = u • T + T*W*T) :
    P*S*P-r • P ≤ P*(T*W*T)*P := by
  have he := congrArg (fun X : Square d => P * X * P) hv
  change P * (S-r • (1 : Square d)) * P = P * (u • T + T*W*T) * P at he
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
    Matrix.smul_mul,hp.idem,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] at he
  exact he.trans_le (add_le_of_nonpos_left (smul_nonpos_of_nonneg_of_nonpos hu h))

theorem compression_norm {S : Square d} (hp : IsProjection P)
    (hs : 0 ≤ S) (hr : 0 ≤ r) (hx : 0 ≤ x)
    (h : P*S*P-r • P ≤ x • (1 : Square d)) :
    ‖P*S*P‖ ≤ r+x := by
  have h₀ := star_left_conjugate_nonneg hs P
  change star P * S * P ≥ 0 at h₀
  rw [show star P = P from hp.hermitian] at h₀
  have h₁ := CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_le_iff_le_add'.mp h) h₀
  refine h₁.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hx]
  exact add_le_add (mul_le_of_le_one_right hr hp.norm_le_one)
    (mul_le_of_le_one_right hx (IsProjection.norm_le_one ⟨conjTranspose_one,Matrix.one_mul _⟩))

end BoundaryDomains.Clock.Curve

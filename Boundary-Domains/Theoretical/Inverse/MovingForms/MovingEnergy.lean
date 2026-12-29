import Theoretical.Inverse.MovingForms.MovingForm
import Theoretical.Inverse.Moving.ProjectionMinimum

/-! # The compressed quadratic form and its norm budget -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem norm_square_order (A : Square d) :
    star A * A ≤ ‖A‖^2 • (1 : Square d) := by
  have hp := star_mul_self_nonneg A
  have hh := IsSelfAdjoint.le_algebraMap_norm_self _ (IsSelfAdjoint.of_nonneg hp)
  rw [Algebra.algebraMap_eq_smul_one,CStarRing.norm_star_mul_self] at hh
  rw [sq]
  exact hh

theorem energy_bound {k : ℝ} (hk : 0 ≤ k) (h : A ≤ k • (1 : Square d)) :
    star B * A * B ≤ (k*‖B‖^2) • (1 : Square d) := by
  have he := star_left_conjugate_le_conjugate h B
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at he
  rw [mul_smul]
  exact he.trans (smul_le_smul_of_nonneg_left (norm_square_order B) hk)

theorem residual_sign {S T : Square d} (hp : IsProjection P)
    (hh : 0 ≤ H) (hs : star S = S)
    (he : T*P = -(L.b • (S*H*(S*P)))) :
    P*T*P ≤ 0 := by
  rw [Matrix.mul_assoc,he,Matrix.mul_neg,Matrix.mul_smul,neg_nonpos]
  refine smul_nonneg L.b_pos.le ?_
  have h := star_left_conjugate_nonneg hh (S*P)
  have he' : star P = P := hp.hermitian
  rwa [star_mul,he',hs,Matrix.mul_assoc,Matrix.mul_assoc P,← Matrix.mul_assoc S] at h

theorem residual_energy {S T W : Square d} (hp : IsProjection P)
    (hs : star S = S) (ht : star T = T)
    (he : T*P = -(L.b • (S*H*(S*P)))) :
    P*(T*W*T)*P = L.b^2 • (star (H*(S*P)) * (S*W*S) * (H*(S*P))) := by
  have hz : P*T = -(L.b • (star (H*(S*P))*S)) := by
    have hu := congrArg star he
    have hP : star P = P := hp.hermitian
    simpa only [Matrix.mul_assoc,star_mul,star_neg,star_smul,star_trivial,hP,hs,ht] using hu
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hz,Matrix.mul_assoc _ T P,he]
  simp only [Matrix.mul_neg,Matrix.neg_mul,smul_neg,neg_neg,Matrix.mul_smul,Matrix.smul_mul,
    sq,mul_smul,Matrix.mul_assoc]

end BoundaryDomains.Clock.Curve

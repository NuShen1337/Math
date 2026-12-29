import Theoretical.Inverse.Moving.IndexBarrier
import Theoretical.Inverse.Moving.WeightedSecant
import Theoretical.Inverse.Clocks.ClockOrder

/-! # The eigenvalue equation on a compressed subspace -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem matrix_bound (h : 0 ≤ A) (h' : A ≤ 1) : ‖A‖ ≤ 1 :=
  (CStarAlgebra.norm_le_norm_of_le_of_nonneg h' h).trans
    (IsProjection.norm_le_one ⟨conjTranspose_one,Matrix.one_mul _⟩)

theorem spin_bound (hR : 0 ≤ R) (hR' : R ≤ 1) :
    0 ≤ R^L.p ∧ R^L.p ≤ 1 :=
  ⟨(hR.posSemidef.pow _).nonneg,by simpa using contraction_power hR hR' (Nat.zero_le L.p)⟩

theorem pencil_line (R H : Square d) (t : ℝ) :
    line (reading L.p L.q R H) (L.c • (R^L.p)) t = L.pencil R H t := by
  rw [line,smul_smul,pencil]

theorem residual_projection
    (h : L.pencil R H t * P = y • P) :
    (L.a • R^L.q - (t*L.c) • R^L.p - y • (1 : Square d))*P =
      -(L.b • (R^L.p * H * (R^L.p * P))) := by
  change (L.a • R^L.q + L.b • (R^L.p * H * R^L.p) - (t*L.c) • R^L.p)*P = _ at h
  rw [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_assoc (R^L.p*H)] at h
  rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,← h]
  abel

theorem spin_identity {S D E : Square d}
    (hd : D*P = -(L.b • (S*H*(S*P)))) (he : E*D = S-r • (1 : Square d)) :
    S*P = r • P - L.b • (E * (S*H*(S*P))) := by
    have hk := congrArg (fun X : Square d => X * P) he
    change E*D*P = (S-r • (1 : Square d))*P at hk
    rw [Matrix.mul_assoc,hd,Matrix.mul_neg,Matrix.mul_smul,Matrix.sub_mul,
      Matrix.smul_mul,Matrix.one_mul] at hk
    exact sub_eq_iff_eq_add.mp hk.symm |>.trans (by abel)

theorem spin_from_error {S D E : Square d}
    (hP : ‖P‖ = 1) (hh : ‖H‖ ≤ 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hd : D*P = -(L.b • (S*H*(S*P)))) (he : E*D = S-r • (1 : Square d))
    (hn : ‖E‖ ≤ L.steep r) (hs : ‖S‖ ≤ 1) :
    ‖S*P‖ ≤ r + L.b*L.steep r*‖S*P‖ := by
  have hz := L.spin_identity (H:=H) (P:=P) (S:=S) (D:=D) (E:=E) (r:=r) hd he
  have h₁ : ‖S*H‖ ≤ 1 := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg H) hs).trans hh)
  have h₂ : ‖S*H*(S*P)‖ ≤ ‖S*P‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h₁)
  have hu := (norm_mul_le E (S*H*(S*P))).trans (mul_le_mul hn h₂ (norm_nonneg _) (L.steep_pos hr).le)
  conv_lhs => rw [hz]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr.1,
    abs_of_pos L.b_pos,hP,mul_one,mul_assoc L.b]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu L.b_pos.le)

end BoundaryDomains.Clock.Curve

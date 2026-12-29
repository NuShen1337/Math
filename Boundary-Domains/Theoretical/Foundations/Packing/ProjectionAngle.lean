import Theoretical.Foundations.Tables.Edge
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # Spherical angles before and after an orthogonal projection -/

noncomputable section
namespace BoundaryDomains.Cycle

open Matrix InnerProductGeometry Real
open scoped Matrix.Norms.L2Operator InnerProductSpace Real

variable {d : ℕ} {P Q : Square d} {z : ℝ}
variable {x y : EuclideanSpace ℂ (Fin d)}

theorem apply_twice (P Q : Square d) (x : EuclideanSpace ℂ (Fin d)) :
    toEuclideanLin (P*Q) x = toEuclideanLin P (toEuclideanLin Q x) := by
  exact DFunLike.congr_fun (toLpLin_mul 2 2 2 P Q) x

theorem hermitian_move (hp : IsProjection P) (x y : EuclideanSpace ℂ (Fin d)) :
    ⟪toEuclideanLin P x,y⟫_ℝ = ⟪x,toEuclideanLin P y⟫_ℝ := by
  have he : (toEuclideanLin P).adjoint = toEuclideanLin P := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint,hp.hermitian]
  have hr (a b : EuclideanSpace ℂ (Fin d)) :
      ⟪a,b⟫_ℝ = RCLike.re ⟪a,b⟫_ℂ := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  rw [hr,hr,← LinearMap.adjoint_inner_left,he]

theorem neighbor_norm (he : ‖P*Q‖ ≤ z) (hx : toEuclideanLin Q x = x) :
    ‖toEuclideanLin P x‖ ≤ z*‖x‖ := by
  have h : ‖toEuclideanLin (P*Q) x‖ ≤ ‖P*Q‖*‖x‖ := by
    rw [l2_opNorm_def]
    exact ((toEuclideanLin (P*Q)).toContinuousLinearMap).le_opNorm x
  rw [apply_twice,hx] at h
  exact h.trans (mul_le_mul_of_nonneg_right he (norm_nonneg x))

theorem residual_ne_zero (he : ‖P*Q‖ ≤ z) (hx : toEuclideanLin Q x = x)
    (hz : z < 1) (hne : x ≠ 0) : x - toEuclideanLin P x ≠ 0 := by
  have ha := (neighbor_norm he hx).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) hz)
  intro h
  exact ha.ne (congrArg norm (sub_eq_zero.mp h).symm)

theorem angle_projected (hp : IsProjection P) (he : ‖P*Q‖ ≤ z)
    (hx : toEuclideanLin Q x = x) (hz : z < 1) (hne : x ≠ 0) :
    angle (x-toEuclideanLin P x) x ≤ Real.arcsin z := by
  have ho : ⟪x-toEuclideanLin P x,toEuclideanLin P x⟫_ℝ = 0 := by
    rw [inner_sub_left,hermitian_move hp x (toEuclideanLin P x),← apply_twice,hp.idem,
      sub_self]
  have ht := angle_add_eq_arcsin_of_inner_eq_zero ho (Or.inl (residual_ne_zero he hx hz hne))
  rw [sub_add_cancel] at ht
  rw [ht]
  exact Real.arcsin_le_arcsin ((div_le_iff₀ (norm_pos_iff.mpr hne)).mpr (neighbor_norm he hx))

theorem angle_closing (hp : IsProjection P) (he : ‖P*Q‖ ≤ z)
    (hx : toEuclideanLin P x = x) (hy : toEuclideanLin Q y = y)
    (hne : x ≠ 0) (hne' : y ≠ 0) :
    Real.arccos z ≤ angle x y := by
  apply Real.arccos_le_arccos
  rw [div_le_iff₀ (mul_pos (norm_pos_iff.mpr hne) (norm_pos_iff.mpr hne'))]
  have hm := hermitian_move hp x y
  rw [hx] at hm
  rw [hm,mul_left_comm z]
  exact (real_inner_le_norm x _).trans
    (mul_le_mul_of_nonneg_left (neighbor_norm he hy) (norm_nonneg x))

end BoundaryDomains.Cycle

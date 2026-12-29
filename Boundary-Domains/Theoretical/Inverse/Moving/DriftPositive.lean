import Theoretical.Inverse.MovingForms.MovingResidual

/-! # Control when a moving eigenvalue reaches zero -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem below_pencil (hR : 0 ≤ R) (hR' : R ≤ 1) (hH : 0 ≤ H) (hH' : H ≤ 1)
    (ht : t ≤ 1) : L.c • R^L.p ≤ L.pencil R H t := by
  have hc : L.c + t*L.c ≤ L.a := by
    have he := mul_le_of_le_one_left L.c_pos.le ht
    unfold a c at *
    linarith [L.b_small]
  have hh := (clock_bracket L.hq L.hp.le hR hR' hH hH').1
  rw [pencil,le_sub_iff_add_le,← add_smul]
  exact (smul_le_smul_of_nonneg_right hc (L.spin_bound hR hR').1).trans
    ((smul_le_smul_of_nonneg_left (contraction_power hR hR' L.hp.le) L.a_pos.le).trans hh)

theorem zero_compression (hp : IsProjection P) (ha : 0 ≤ A) (hab : A ≤ B)
    (hy : y ≤ 0) (he : B*P = y • P) : P*A*P = 0 := by
  have hh := star_left_conjugate_le_conjugate hab P
  have hl := star_left_conjugate_nonneg ha P
  have hs : star P = P := hp.hermitian
  rw [hs] at hl hh
  have hn : 0 ≤ P := by
    have hv := star_mul_self_nonneg P
    rwa [hs,hp.idem] at hv
  rw [Matrix.mul_assoc P B,he,Matrix.mul_smul,hp.idem] at hh
  exact le_antisymm (hh.trans (smul_nonpos_of_nonpos_of_nonneg hy hn)) hl

theorem large_read (hR : 0 ≤ R) (hR' : R ≤ 1) (hp : IsProjection P) :
    ‖P*(L.c • R^L.p)*P‖ ≤ L.c := by
  obtain ⟨hs,hu⟩ := L.spin_bound hR hR'
  have hn : ‖P*R^L.p*P‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      hp.norm_le_one).trans ?_)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      hp.norm_le_one).trans (matrix_bound hs hu))
  rw [Matrix.mul_smul,Matrix.smul_mul,norm_smul,Real.norm_eq_abs,abs_of_pos L.c_pos]
  exact mul_le_of_le_one_right L.c_pos.le hn

end BoundaryDomains.Clock.Curve

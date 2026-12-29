import Theoretical.Inverse.Moving.DriftPositive
import Theoretical.Inverse.MovingForms.MovingConstant
import Theoretical.Inverse.Profiles.FastStep

/-! # The lower comparison for an arbitrary positive contraction -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem local_barrier (hR : 0 ≤ R) (hR' : R ≤ 1) (hH : 0 ≤ H) (hH' : H ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) (hy : 0 ≤ y)
    (hx : x < y-L.c*(L.cap y+L.excess (L.cap y))*t)
    (hp : IsProjection P) (h₁ : ‖P‖ = 1) (he : L.pencil R H t * P = x • P) :
    ‖P * (L.c • R^L.p) * P‖ ≤ L.c*(L.cap y+L.excess (L.cap y)) := by
  have hu := L.excess_nonneg (L.cap y)
  have hv := L.cap_spec hy
  rcases le_total L.a y with ha|ha
  · refine (L.large_read hR hR' hp).trans (le_mul_of_one_le_right L.c_pos.le ?_)
    exact (L.cap_eq ha).ge.trans (le_add_of_nonneg_right hu)
  rcases le_or_gt x 0 with h₀|h₀
  · have hn := smul_nonneg L.c_pos.le (L.spin_bound hR hR').1
    rw [zero_compression hp hn (L.below_pencil hR hR' hH hH' ht') h₀ he,norm_zero]
    exact mul_nonneg L.c_pos.le (add_nonneg hv.1 hu)
  have hh : x ≤ y-t*L.c*L.cap y := by
    linarith [mul_nonneg (mul_nonneg ht.le L.c_pos.le) hu]
  obtain ⟨r,hr,hc,hk⟩ := L.root_below hy ha h₀ hh
  rw [← hk] at he
  rw [Matrix.mul_smul,Matrix.smul_mul,norm_smul,Real.norm_eq_abs,abs_of_pos L.c_pos]
  exact mul_le_mul_of_nonneg_left ((L.compression_bound hR hR' hH hH' ht' hr hp h₁ he).trans
    (add_le_add hc (L.excess_mono (Set.Ioc_subset_Icc_self hr) hv hc))) L.c_pos.le

theorem lower_moving (hR : 0 ≤ R) (hR' : R ≤ 1) (hH : 0 ≤ H) (hH' : H ≤ 1)
    (hy : (reading L.p L.q R H).IsHermitian)
    (hf : (nextReading L.p L.q R H).IsHermitian) (i : Fin d) :
    L.fast (values hy i) ≤ values hf i := by
  let B := L.c • R^L.p
  have hb : B.IsHermitian := (smul_nonneg L.c_pos.le
    (L.spin_bound hR hR').1).posSemidef.isHermitian
  obtain ⟨h₀,h₁,h₂⟩ := clock_positive L.hq L.hp.le hR hR' hH hH'
  have hv : 0 ≤ values hy i := (value_window (h₀.trans h₁) h₂ i).1
  have he := same_eigenvalue (line_hermitian hy hb 0) hy i (by simp [line])
  have hu := same_eigenvalue (line_hermitian hy hb 1) hf i (by rw [line,one_smul]; rfl)
  rw [← hu,fast]
  refine index_barrier hy hb i he ?_
  intro t ht hh P hp hn hw
  exact L.local_barrier hR hR' hH hH' ht.1 ht.2 hv hh hp hn
    (by rw [← L.pencil_line]; exact hw)

end BoundaryDomains.Clock.Curve

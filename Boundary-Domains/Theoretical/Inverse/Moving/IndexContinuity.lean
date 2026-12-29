import Statement.Inverse.Profiles.ComparisonData
import Theoretical.Inverse.Spectra.OrderedError

/-! # Continuity of a fixed ordered eigenvalue along a pencil -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem value_gap (ha : A.IsHermitian) (hb : B.IsHermitian) (i : Fin d) :
    dist (values ha i) (values hb i) ≤ dist A B := by
  have he : ‖form ha.eigenvectorUnitary (values ha)-form hb.eigenvectorUnitary
      (values hb)‖ ≤ ‖A-B‖ := by rw [← represent ha,← represent hb]
  have h₁ := form_norm_le (values_mono ha) (values_mono hb) he i
  have h₂ := form_norm_le (values_mono hb) (values_mono ha)
    ((norm_sub_rev _ _).le.trans he) i
  rw [Real.dist_eq,dist_eq_norm,abs_le]
  constructor <;> linarith

theorem line_hermitian (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    (line A B t).IsHermitian := by
  unfold line
  exact ha.sub (hb.smul (show IsSelfAdjoint t from rfl))

theorem line_continuous (A B : Square d) : Continuous (line A B) := by
  unfold line
  fun_prop

theorem value_continuous (ha : A.IsHermitian) (hb : B.IsHermitian) (i : Fin d) :
    Continuous (fun t => values (line_hermitian ha hb t) i) := by
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  have hh := (line_continuous A B).continuousAt (x:=t)
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun u => value_gap (line_hermitian ha hb u) (line_hermitian ha hb t) i)
    (tendsto_iff_dist_tendsto_zero.mp hh))

end BoundaryDomains.Clock.Curve

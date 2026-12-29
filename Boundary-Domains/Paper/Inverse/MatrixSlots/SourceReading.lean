import Paper.Inverse.MatrixSlots.FiberLift

/-! # Rational lower pins automatically fit in the available slots -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

open Tracial

theorem projection_upper {w : Ultrafilter ℕ} (hw : (w : Filter ℕ) ≤ atTop)
    {P : Product w} (hp : star P=P) (hi : P*P=P) :
    (tau w P).re ≤ 1 := by
  obtain ⟨A,rfl,ha⟩ := projection_lift hp hi
  apply le_of_tendsto (representative_limit w ha)
  filter_upwards [(eventually_gt_atTop 0).filter_mono hw] with n hn
  apply (div_le_one (by positivity : (0:ℝ) < n)).mpr
  have h := Residual.complement_rank (ha n)
  exact_mod_cast (show (A.val n).rank ≤ n by omega)

theorem quota_le {w : Ultrafilter ℕ} (hw : (w : Filter ℕ) ≤ atTop)
    {P : Product w} (hp : star P=P) (hi : P*P=P)
    (hk : 0 < k) (he : (l:ℝ)/k ≤ (tau w P).re) : l ≤ k := by
  exact_mod_cast (div_le_one (by positivity : (0:ℝ) < k)).mp (he.trans (projection_upper hw hp hi))

end BoundaryDomains.RankRing

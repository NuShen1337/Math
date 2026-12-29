import Paper.Foundations.Padded.PaddedHit
import Theoretical.Foundations.Padded.PaddedNear

/-! # Dimension attainment and the whole constant interval -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable [Fintype V] {e : ℕ}

theorem Constant.window (c : Constant X m (Effective.Halt e)) (p : ℕ) (hz : 0 ≤ z)
    (hn : 4*((baseSize X m:ℝ)+p)*z ≤ 1) :
    envelope .complex (padded X m p).Adj z = capValue m (Effective.Halt e) ∧
    ∃ d, 0 < d ∧ optimum .complex (padded X m p).Adj d 0 = capValue m (Effective.Halt e) := by
  obtain ⟨d,hd,he⟩ := c.base_hit
  have hw := c.extend_hit p hd he
  refine ⟨le_antisymm (c.padded_cap p hz hn) ?_,d,hd,hw⟩
  exact hw.ge.trans ((optimum_mono _ _ d le_rfl hz).trans (optimum_le_envelope _ _ hd hz))

theorem Constant.endpoints (c : Constant X m (Effective.Halt e)) (p : ℕ) :
    strict .complex (padded X m p).Adj = capValue m (Effective.Halt e) ∧
    soft .complex (padded X m p).Adj = capValue m (Effective.Halt e) := by
  have he := (c.window p le_rfl (by simp)).1
  refine ⟨he,le_antisymm ?_ (he.ge.trans (strict_le_soft _ _))⟩
  have hr : 0 < 4*((baseSize X m:ℝ)+p) := by
    have := c.base_pos
    positivity
  exact (soft_le_envelope _ _ (inv_pos.mpr hr)).trans_eq
    (c.window p (inv_pos.mpr hr).le (mul_inv_cancel₀ hr.ne').le).1

end BoundaryDomains.Saturation

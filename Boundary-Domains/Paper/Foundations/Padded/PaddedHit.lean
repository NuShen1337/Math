import Paper.Foundations.Padded.PaddedCap
import Theoretical.Foundations.Padded.PaddedLower

/-! # The independent and halting branches both have strict witnesses -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable [Fintype V] {e : ℕ}

theorem Constant.base_hit (c : Constant X m (Effective.Halt e)) :
    ∃ d, 0 < d ∧ optimum .complex (base X m).Adj d 0 = capValue m (Effective.Halt e) := by
  have hm (d) (hd : 0 < d) : optimum .complex (base X m).Adj d 0 ≤ capValue m (Effective.Halt e) :=
    (optimum_le_envelope _ _ hd le_rfl).trans (c.base_cap le_rfl (by simp))
  by_cases ht : Effective.Halt e
  · obtain ⟨d,hd,hr⟩ := c.yes ht
    refine ⟨d,hd,le_antisymm (hm d hd) ?_⟩
    refine le_trans ?_ (lift_left _ _ _ _ le_rfl)
    rw [Clip.optimum_repeat _ _ _ _ le_rfl,hr]
    simp [capValue,ht]
  · refine ⟨1,one_pos,le_antisymm (hm _ one_pos) ?_⟩
    simpa only [c.side_size,capValue,ht,↓reduceIte] using base_independent X m one_pos

theorem Constant.base_hit_no (c : Constant X m (Effective.Halt e)) (ht : ¬Effective.Halt e) (hd : 0 < d) :
    optimum .complex (base X m).Adj d 0 = capValue m (Effective.Halt e) := by
  refine le_antisymm ((optimum_le_envelope _ _ hd le_rfl).trans
    (c.base_cap le_rfl (by simp))) ?_
  simpa only [c.side_size,capValue,ht,↓reduceIte] using base_independent X m hd

theorem Constant.extend_hit (c : Constant X m (Effective.Halt e)) (p : ℕ) (hd : 0 < d)
    (he : optimum .complex (base X m).Adj d 0 = capValue m (Effective.Halt e)) :
    optimum .complex (padded X m p).Adj d 0 = capValue m (Effective.Halt e) := by
  refine le_antisymm ((optimum_le_envelope _ _ hd le_rfl).trans
    (c.padded_cap p le_rfl (by simp))) ?_
  exact he.ge.trans (extend_padding X m p d le_rfl)

end BoundaryDomains.Saturation

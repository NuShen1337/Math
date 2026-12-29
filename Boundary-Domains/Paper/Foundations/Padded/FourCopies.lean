import Statement.Foundations.Oracle.JumpData
import Statement.Foundations.Padded.PaddedModel
import Theoretical.Foundations.Clipping.Multiplicity
import Paper.Foundations.Resources.Stability

/-! # A one-unit approximation at the supplied window decides the constant-gap input -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable [Fintype V] {e : ℕ}

theorem Constant.soft_yes (c : Constant X m (Effective.Halt e)) (hy : Effective.Halt e) :
    soft .complex X.Adj = m := by
  have hr : 0 < 16*(Fintype.card V:ℝ) := by
    have := c.size_pos
    positivity
  obtain ⟨d,hd,he⟩ := c.yes hy
  have hl := (optimum_le_envelope .complex X.Adj hd (le_refl 0)).trans
    (strict_le_soft _ _)
  refine le_antisymm ?_ (he.ge.trans hl)
  exact (soft_le_envelope _ _ (inv_pos.mpr hr)).trans
    (c.upper _ (inv_pos.mpr hr).le (mul_inv_cancel₀ hr.ne').le)

theorem Constant.four (c : Constant X m (Effective.Halt e)) {D : ℕ} (hd : 0 < D) (hz : 0 ≤ z)
    (hn : 16*(Fintype.card V:ℝ)*z ≤ 1)
    (hr : soft .complex (Clip.repeatGraph X 4).Adj - 1 ≤
      capped .complex (Clip.repeatGraph X 4).Adj D z) :
    Effective.Halt e ↔ 4*(m:ℝ)-3/2 ≤ capped .complex (Clip.repeatGraph X 4).Adj D z := by
  constructor
  · intro hy
    rw [Clip.soft_repeat,c.soft_yes hy] at hr
    norm_num only [Nat.cast_ofNat] at hr
    linarith
  · intro ht
    by_contra hf
    have hu := ht.trans (capped_le_envelope _ _ hz hd)
    rw [Clip.envelope_repeat _ _ _ hz] at hu
    norm_num only [Nat.cast_ofNat] at hu
    linarith [c.no hf _ hz hn]

theorem Constant.four_envelope (c : Constant X m (Effective.Halt e)) {D : ℕ} (hd : 0 < D) (hz : 0 < z)
    (hn : 16*(Fintype.card V:ℝ)*z ≤ 1)
    (hr : envelope .complex (Clip.repeatGraph X 4).Adj z - 1 ≤
      capped .complex (Clip.repeatGraph X 4).Adj D z) :
    Effective.Halt e ↔ 4*(m:ℝ)-3/2 ≤ capped .complex (Clip.repeatGraph X 4).Adj D z := by
  exact c.four hd hz.le hn ((sub_le_sub (soft_le_envelope _ _ hz) (le_refl (1:ℝ))).trans hr)

end BoundaryDomains.Saturation
